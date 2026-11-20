"""Two-anchor system at an edge of K-degree 2.  EXPLORED.

  python3 -I two_anchor.py MODE NSAT NCASES SEED

MODE
  anchor0   one-point system at point 0 only (the system of note 14 §5)
  gf2       anchors 0 and 2, one-point rows, capacity, cross links, numpy GF(2)
  gf2d      the gf2 rows plus the degree rows on D, reduced mod 2
  tri       cube 1007: kind-2 pairs {0,1}, {0,2}, {1,2}.  Same rows as gf2d,
            with mu_2 and nu_2 twin on edge 2 and that edge saturated
  milp      one-point rows over Z, cross links, degree rows, HiGHS LP then ILP
  lp        the milp row set, linprog only.  Capacity is not in this row set.

NSAT = 2: kind-2 edge-pairs {0,1} and {0,2}, and no other kind-2 pair through
edge 0.  NSAT = 3: positive control, also {0,3}.  Theorem P' says that case
has no residual, so the system must come out inconsistent or infeasible.

Anchor 2 is the even point of edge 1.  Kind 2 of {0,1} forces mu and nu-tilde
at point 2 to be the twin map on edge 0.  The rest of those two involutions is
drawn at random.  A drawn star need not extend to a full 14-point star cocycle,
so a consistent sample is a relaxation.  An inconsistent sample is a certificate
only for that star; the script records which rows it uses.

Cross link, for a vertex v that avoids edges 0 and 1 (k-general, symmetry):
  2 in Phi_0(v)  iff  0 in Phi_2(v)
  1 in Phi_2(v)  iff  3 in Phi_0(tv)
and the same two statements at tv.

Degree row on D, the 24 vertices that avoid edges 0, 1 and 2 (k = 14):
  deg_D(v) = 2 + n_12(v),
  n_12(v) = [4 in Phi_2(v)] + [5 in Phi_2(v)] + [4 in Phi_2(tv)] + [5 in Phi_2(tv)].
The 2 is (k - 2) - (4 + 4 + 4) + 1 + 1, i.e. far degree 12, four neighbours on
each of the edges 0, 1, 2, and one neighbour on each of the kind-2 pairs
{0,1} and {0,2}.  n_12(v) is the number on the pair {1,2}, read off Phi_2.
Adjacency variables are the flip-invariant bits on D.  v is not adjacent to tv.

Linearization.  The capacity row at a mate pair has, on each option, the
product of two letter indicators.  That product is a constant of the option, so
the row is linear in the option variable.  The degree row is linear in the
adjacency bits and in the option indicators.  No auxiliary product variable
enters those rows.  A product of an option variable and an adjacency variable
is not required for them.

Rows are not dropped: the log prints the size of each family.
"""
import itertools
import random
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

MODE = sys.argv[1]
NSAT = int(sys.argv[2])
NCASES = int(sys.argv[3]) if len(sys.argv) > 3 else 1
SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 1

TW = lambda z: z ^ 1
Y0 = list(range(2, 14))
SAT0 = tuple(range(1, NSAT + 1))
OUT0 = list(range(2 * (NSAT + 1), 14))


def rand_fpf(points, rng):
    pts = points[:]
    rng.shuffle(pts)
    inv = {}
    for i in range(0, len(pts), 2):
        inv[pts[i]] = pts[i + 1]
        inv[pts[i + 1]] = pts[i]
    return inv


def draw_anchor0(rng):
    """Same draw as scripts/z2_q0_parity/q0_onepoint_deg2.py."""
    while True:
        mu = rand_fpf(OUT0, rng)
        nu = rand_fpf(OUT0, rng)
        bad = False
        for s in range(NSAT + 1, 7):
            if mu[2 * s] == 2 * s + 1 and nu[2 * s] == 2 * s + 1:
                bad = True
                break
        if bad:
            continue
        for s in SAT0:
            mu[2 * s] = 2 * s + 1
            mu[2 * s + 1] = 2 * s
            nu[2 * s] = 2 * s + 1
            nu[2 * s + 1] = 2 * s
        return mu, nu


def draw_anchor2(rng, twin_edges=()):
    """mu_2, nu_2 twin on edge 0, and on each edge in twin_edges.

    The remaining points are a random fixed-point-free involution.  A twin
    edge here is a kind-2 pair through edge 1.
    """
    mu = {0: 1, 1: 0}
    nu = {0: 1, 1: 0}
    forced = {0}
    for s in twin_edges:
        mu[2 * s] = 2 * s + 1
        mu[2 * s + 1] = 2 * s
        nu[2 * s] = 2 * s + 1
        nu[2 * s + 1] = 2 * s
        forced.add(s)
    free = [z for z in range(14) if z // 2 not in forced and z // 2 != 1]
    mu.update(rand_fpf(free, rng))
    nu.update(rand_fpf(free, rng))
    return mu, nu


def pairs_of(points):
    return [frozenset(p) for p in itertools.combinations(points, 2)]


def nonmu_pairs(mu, points):
    return [S for S in pairs_of(points) if mu[min(S)] != max(S)]


def far_vertices(avoid_edges):
    pts = [z for z in range(14) if z // 2 not in avoid_edges]
    return [frozenset(p) for p in itertools.combinations(pts, 2) if p[0] // 2 != p[1] // 2]


def orbits(verts):
    return [v for v in verts if min(v) % 2 == 0]


def n_letter(A, B, s):
    e, o = 2 * s, 2 * s + 1
    return (e in A) + (o in A) + (e in B) + (o in B)


def letter_ok(v, A, B, sat):
    base = {z // 2 for z in v}
    for s in sat:
        n = n_letter(A, B, s)
        if s in base:
            if n:
                return False
        elif n != 1:
            return False
    return True


def build_options(mu, nu, anchor_edge, sat):
    points = [z for z in range(14) if z // 2 != anchor_edge]
    good = nonmu_pairs(mu, points)
    W = far_vertices({anchor_edge})
    orb = orbits(W)
    var = []
    for oi, v in enumerate(orb):
        for A in good:
            for B in good:
                if letter_ok(v, A, B, sat):
                    var.append((oi, v, A, B))
    return var, orb, good, points


def vt(v, A, B):
    """(vertex, Phi, Psi) for v and for tv.  Psi(v) = t Phi(tv)."""
    tv = frozenset(TW(z) for z in v)
    return ((v, A, frozenset(TW(z) for z in B)),
            (tv, B, frozenset(TW(z) for z in A)))


class System:
    def __init__(self):
        self.rows = []          # (family, coef dict, rhs) integer rows
        self.nvar = 0

    def add_var_block(self, n):
        base = self.nvar
        self.nvar += n
        return base

    def add(self, fam, coef, rhs):
        c = {i: v for i, v in coef.items() if v}
        self.rows.append((fam, c, int(rhs)))


def fill_anchor(sys, var, orb, mu, nu, points, base, tag):
    """One-point rows.  base is the first variable index of this anchor."""

    def idx(j):
        return base + j

    by_orbit = [[] for _ in orb]
    for j, (oi, v, A, B) in enumerate(var):
        by_orbit[oi].append(j)

    for oi in range(len(orb)):
        sys.add(f"{tag}.orbit", {idx(j): 1 for j in by_orbit[oi]}, 1)

    # Step A.  Each non-mu pair is Phi of exactly one vertex.
    nonmu = nonmu_pairs(mu, points)
    for S in nonmu:
        coef = {}
        for j, (oi, v, A, B) in enumerate(var):
            hit = (A == S) + (B == S)
            if hit:
                coef[idx(j)] = hit
        sys.add(f"{tag}.A", coef, 1)

    # Step B and B', summed over both vertices of the orbit.
    for a in points:
        for x in points:
            if a // 2 == x // 2:
                continue
            coef = {}
            for j, (oi, v, A, B) in enumerate(var):
                hit = 0
                for u, P, Q in vt(v, A, B):
                    if a in u and x in P:
                        hit += 1
                if hit:
                    coef[idx(j)] = hit
            rhs = 2 - int(mu[x] == a) - int(nu[x] == TW(a))
            sys.add(f"{tag}.B", coef, rhs)
        coef_ov = {}
        coef_tw = {}
        for j, (oi, v, A, B) in enumerate(var):
            h1 = h2 = 0
            for u, P, Q in vt(v, A, B):
                if a in u and a in P:
                    h1 += 1
                if a in u and TW(a) in P:
                    h2 += 1
            if h1:
                coef_ov[idx(j)] = h1
            if h2:
                coef_tw[idx(j)] = h2
        sys.add(f"{tag}.Bov", coef_ov, 1 - int(nu[a] == TW(a)))
        sys.add(f"{tag}.Btw", coef_tw, 1 - int(mu[a] == TW(a)))

    # C4, the same right-hand side as q0_onepoint_deg2.py.
    beta = {z: TW(nu[z]) for z in points}
    binv = {w: nu[TW(w)] for w in points}
    mu1 = {w: TW(mu[TW(w)]) for w in points}
    for u in points:
        for w in points:
            if w // 2 == u // 2 and w != u:
                rhs = 2 - 2 * int(mu[u] == nu[u])
            elif w == beta[u]:
                rhs = 1 - int(u == w)
            else:
                rhs = 2 - int(u == w) - int(mu[u] == binv[w]) - int(beta[u] == mu1[w])
            coef = {}
            for j, (oi, v, A, B) in enumerate(var):
                hit = 0
                for uu, P, Q in vt(v, A, B):
                    if u in P and w in Q:
                        hit += 1
                if hit:
                    coef[idx(j)] = hit
            sys.add(f"{tag}.C4", coef, rhs)

    # Capacity is added by add_cap_gf2.  The published row (note 14) is a parity
    # row: the product of the two letter counts on an option is a constant, and
    # only its parity is stored.  The integer lift of that product is not the
    # same expression, so the MILP does not repeat it.


def add_cap_gf2(sys, var, mu, nu, points, base, tag):
    """Parity capacity row, copied from q0_onepoint_deg2.py.

    For an option (A, B) = (Phi(v), Phi(tv)) and an edge s with points e, o,
    qe = [e in A] + [e in B] and qo = [o in A] + [o in B].  The row sums
    (qe * qo) mod 2.  The product is a constant of the option, so no auxiliary
    variable is introduced.
    """
    anchor_edge = 0 if tag == "a0" else 1
    n = 0
    for s in range(7):
        if s == anchor_edge:
            continue
        e, o = 2 * s, 2 * s + 1
        if e not in mu or o not in mu:
            continue
        q0s = int(mu[e] == o) + int(nu[e] == o)
        s0 = sum((int(mu[u] == e) + int(nu[u] == e)) * (int(mu[u] == o) + int(nu[u] == o))
                 for u in points)
        coef = {}
        for j, (oi, v, A, B) in enumerate(var):
            qe = (e in A) + (e in B)
            qo = (o in A) + (o in B)
            if (qe * qo) & 1:
                coef[base + j] = 1
        sys.add(f"{tag}.cap", coef, (2 - q0s - s0) & 1)
        n += 1
    return n


def add_cross(sys, var0, base0, var2, base2):
    """Four cross links per orbit that avoids edges 0 and 1."""
    pos2 = {}
    for j, (oi, v, A, B) in enumerate(var2):
        pos2.setdefault(v, []).append(j)
    by0 = {}
    for j, (oi, v, A, B) in enumerate(var0):
        if {z // 2 for z in v} & {0, 1}:
            continue
        by0.setdefault(v, []).append(j)
    specs = (
        ("x.2inA0", lambda A, B: int(2 in A), "x.0inA2", lambda A, B: int(0 in A)),
        ("x.3inB0", lambda A, B: int(3 in B), "x.1inA2", lambda A, B: int(1 in A)),
        ("x.2inB0", lambda A, B: int(2 in B), "x.0inB2", lambda A, B: int(0 in B)),
        ("x.3inA0", lambda A, B: int(3 in A), "x.1inB2", lambda A, B: int(1 in B)),
    )
    n = 0
    for v, js0 in by0.items():
        js2 = pos2[v]
        for fam0, f0, fam2, f2 in specs:
            coef = {}
            for j in js0:
                A, B = var0[j][2], var0[j][3]
                bit = f0(A, B)
                if bit:
                    coef[base0 + j] = coef.get(base0 + j, 0) + bit
            for j in js2:
                A, B = var2[j][2], var2[j][3]
                bit = f2(A, B)
                if bit:
                    coef[base2 + j] = coef.get(base2 + j, 0) - bit
            sys.add("cross", coef, 0)
            n += 1
    return n


def add_degree(sys, var2, base2, a_base, d_orbs):
    """deg_D(v) = 2 + n_12(v) for each orbit representative in D.

    Adjacency variables start at a_base: C(12,2) pairs, two bits each,
    ordered by the index in d_orbs.
    """
    index = {v: i for i, v in enumerate(d_orbs)}
    n_orb = len(d_orbs)
    # pair (i,j) i < j -> two variables at a_base + 2*pair_no and +1
    pair_no = {}
    t = 0
    for i in range(n_orb):
        for j in range(i + 1, n_orb):
            pair_no[(i, j)] = t
            t += 1
    n_bits = 2 * t

    def bits_of(i):
        out = []
        for j in range(n_orb):
            if j == i:
                continue
            a, b = (i, j) if i < j else (j, i)
            p = pair_no[(a, b)]
            out.append(a_base + 2 * p)
            out.append(a_base + 2 * p + 1)
        return out

    pos = {}
    for j, (oi, v, A, B) in enumerate(var2):
        if v in index:
            pos.setdefault(v, []).append(j)
    for v, i in index.items():
        coef = {b: 1 for b in bits_of(i)}
        for j in pos[v]:
            A, B = var2[j][2], var2[j][3]
            n12 = (4 in A) + (5 in A) + (4 in B) + (5 in B)
            if n12:
                coef[base2 + j] = coef.get(base2 + j, 0) - n12
        sys.add("deg", coef, 2)
    return n_bits


def gf2_eliminate(rows, nvar):
    """Numpy GF(2).  Returns (verdict, rank, certificate row indices or None)."""
    words = (nvar + 63) // 64
    piv = {}
    for i, (coef, rhs) in enumerate(rows):
        cur = np.zeros(words, dtype=np.uint64)
        for j, v in coef.items():
            if v & 1:
                cur[j >> 6] ^= np.uint64(1) << np.uint64(j & 63)
        cr = rhs & 1
        src = 1 << i
        while True:
            nz = int(np.flatnonzero(cur)[0]) if cur.any() else -1
            if nz < 0:
                if cr == 1:
                    cert = [t for t in range(i + 1) if (src >> t) & 1]
                    return "INCONSISTENT", len(piv), cert
                break
            word = int(cur[nz])
            pb = word & -word
            key = nz * 64 + (pb.bit_length() - 1)
            if key in piv:
                pv, pr, ps = piv[key]
                cur ^= pv
                cr ^= pr
                src ^= ps
            else:
                piv[key] = (cur.copy(), cr, src)
                break
    return "consistent", len(piv), None


def report_cert(sys, cert):
    fam = {}
    acc = {}
    rhs = 0
    for i in cert:
        name, coef, r = sys.rows[i]
        fam[name] = fam.get(name, 0) + 1
        rhs += r
        for j, v in coef.items():
            acc[j] = acc.get(j, 0) + v
    odd = sum(1 for v in acc.values() if v & 1)
    print(f"  certificate rows {len(cert)} families {fam}")
    print(f"  re-sum: odd coefficients {odd}, rhs mod 2 = {rhs & 1}")


def to_gf2_pairs(sys):
    return [(coef, rhs) for fam, coef, rhs in sys.rows]


def solve_gf2(mu0, nu0, mu2, nu2, with_cross, with_degree=False, sat2=(0,)):
    var0, orb0, _, pts0 = build_options(mu0, nu0, 0, SAT0)
    sys = System()
    b0 = sys.add_var_block(len(var0))
    t0 = time.time()
    fill_anchor(sys, var0, orb0, mu0, nu0, pts0, b0, "a0")
    add_cap_gf2(sys, var0, mu0, nu0, pts0, b0, "a0")
    extra = ""
    if with_cross:
        var2, orb2, _, pts2 = build_options(mu2, nu2, 1, sat2)
        b2 = sys.add_var_block(len(var2))
        fill_anchor(sys, var2, orb2, mu2, nu2, pts2, b2, "a2")
        add_cap_gf2(sys, var2, mu2, nu2, pts2, b2, "a2")
        ncross = add_cross(sys, var0, b0, var2, b2)
        extra = f", anchor2 vars {len(var2)}, cross rows {ncross}"
        if with_degree:
            d_orbs = orbits(far_vertices({0, 1, 2}))
            a_base = sys.nvar
            nbits = add_degree(sys, var2, b2, a_base, d_orbs)
            sys.nvar += nbits
            extra += f", adj bits {nbits}"
    fam = {}
    for name, coef, rhs in sys.rows:
        fam[name] = fam.get(name, 0) + 1
    print(f"  build {time.time()-t0:.1f}s vars {sys.nvar}{extra} rows {len(sys.rows)} {fam}",
          flush=True)
    t1 = time.time()
    verdict, rank, cert = gf2_eliminate(to_gf2_pairs(sys), sys.nvar)
    print(f"  GF(2) {verdict} rank {rank} in {time.time()-t1:.1f}s", flush=True)
    if cert is not None:
        report_cert(sys, cert)
    return verdict


def solve_milp(mu0, nu0, mu2, nu2, tlim, kinds=("LP", "ILP")):
    var0, orb0, _, pts0 = build_options(mu0, nu0, 0, SAT0)
    var2, orb2, _, pts2 = build_options(mu2, nu2, 1, (0,))
    d_orbs = orbits(far_vertices({0, 1, 2}))
    sys = System()
    b0 = sys.add_var_block(len(var0))
    fill_anchor(sys, var0, orb0, mu0, nu0, pts0, b0, "a0")
    b2 = sys.add_var_block(len(var2))
    fill_anchor(sys, var2, orb2, mu2, nu2, pts2, b2, "a2")
    add_cross(sys, var0, b0, var2, b2)
    a_base = sys.nvar
    nbits = add_degree(sys, var2, b2, a_base, d_orbs)
    sys.nvar += nbits
    print(f"  MILP vars {sys.nvar} (adj bits {nbits}) rows {len(sys.rows)}", flush=True)
    print("  families", dict(__import__("collections").Counter(
        name for name, _, _ in sys.rows)), flush=True)
    ri, ci, dat = [], [], []
    lb = np.empty(len(sys.rows))
    ub = np.empty(len(sys.rows))
    for r, (fam, coef, rhs) in enumerate(sys.rows):
        lb[r] = ub[r] = rhs
        for j, v in coef.items():
            ri.append(r)
            ci.append(j)
            dat.append(v)
    A = sp.csr_matrix((dat, (ri, ci)), shape=(len(sys.rows), sys.nvar))
    if "LP" in kinds:
        t0 = time.time()
        res = linprog(np.zeros(sys.nvar), A_eq=A, b_eq=lb, bounds=(0, 1),
                      method="highs", options={"time_limit": tlim, "presolve": True})
        msg = " ".join(res.message.split()) if res.message else ""
        print(f"  linprog status {res.status} {msg} {time.time()-t0:.1f}s x_is_none {res.x is None}",
              flush=True)
        if res.x is not None:
            ax = A @ res.x
            viol = float(np.max(np.abs(ax - lb)))
            frac = int(np.sum((res.x > 1e-6) & (res.x < 1 - 1e-6)))
            print(f"  linprog max |Ax-b| {viol:.3e} fractional {frac} of {sys.nvar}",
                  flush=True)
        # linprog: 0 optimal, 2 infeasible
        if res.status == 2:
            return "infeasible"
        if res.status != 0:
            return "no verdict (LP)"
    if "ILP" in kinds:
        t0 = time.time()
        res = milp(c=np.zeros(sys.nvar),
                   constraints=LinearConstraint(A, lb, ub),
                   integrality=np.ones(sys.nvar),
                   bounds=Bounds(0, 1),
                   options={"time_limit": tlim, "disp": False, "presolve": True})
        msg = " ".join(res.message.split()) if res.message else ""
        print(f"  ILP status {res.status} {msg} {time.time()-t0:.1f}s", flush=True)
        if res.status == 2:
            return "infeasible"
        if res.status != 0:
            return "no verdict (ILP)"
    return "feasible"


def main():
    rng = random.Random(SEED)
    for t in range(NCASES):
        mu0, nu0 = draw_anchor0(rng)
        print(f"case {t} NSAT {NSAT} mu0 {[mu0[z] for z in range(2, 14)]}", flush=True)
        if MODE == "anchor0":
            solve_gf2(mu0, nu0, None, None, False)
            continue
        # tri: the three pairs {0,1}, {0,2}, {1,2} are kind 2 (cube 1007).
        twin2 = (2,) if MODE == "tri" else ()
        sat2 = (0, 2) if MODE == "tri" else (0,)
        mu2, nu2 = draw_anchor2(rng, twin2)
        # Forced by kind 2 of {0,1}.  Abort if the draw missed it.
        assert mu0[2] == 3 and nu0[2] == 3
        assert mu2[0] == 1 and nu2[0] == 1
        assert (nu0[2] == TW(2)) == (mu2[0] == TW(0))
        assert (nu2[0] == TW(0)) == (mu0[2] == TW(2))
        if MODE == "tri":
            assert mu2[4] == 5 and nu2[4] == 5
        if MODE == "gf2":
            solve_gf2(mu0, nu0, mu2, nu2, True)
        elif MODE == "gf2d":
            solve_gf2(mu0, nu0, mu2, nu2, True, with_degree=True)
        elif MODE == "tri":
            solve_gf2(mu0, nu0, mu2, nu2, True, with_degree=True, sat2=sat2)
        elif MODE in ("milp", "lp"):
            solve_milp(mu0, nu0, mu2, nu2, tlim=90.0,
                       kinds=("LP",) if MODE == "lp" else ("LP", "ILP"))
        else:
            raise SystemExit(f"unknown mode {MODE}")


if __name__ == "__main__":
    main()
