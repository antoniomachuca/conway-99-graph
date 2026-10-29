"""Three-anchor system at an edge of K-degree 2.  EXPLORED.

  python3 -I three_anchor.py MODE NSAT NCASES SEED

MODE
  a0       anchor 0 only, the positive-control shape of note 14 and note 16
  gf2      anchors 0, 2 and 4: one-point rows, capacity, cross links, flip5
  gf2d     gf2 plus the degree rows on D
  tri      cube 1007: kind-2 pairs {0,1}, {0,2}, {1,2}.  Rows of gf2d.
           NSAT is ignored; this is not the NSAT = 3 control.
  lp       equality rows of gf2d, capacity omitted, HiGHS linprog
  letters  lp plus the letter-class product inequalities of note 16 §3

NSAT = 2: kind-2 pairs {0,1} and {0,2} through edge 0, and no other.
NSAT = 3: positive control, also {0,3}.  Theorem P' says this is empty.
A consistent NSAT = 3 run means the encoding is wrong.

Anchor 4 is point 4, the even point of edge 2.  Kind 2 of {0,2} forces the
twin map on edge 0 at point 4, the same way kind 2 of {0,1} forces it at
point 2.  The odd point 5 is read by flip:
  5 in Phi_0(v) iff 1 in Phi_4(tv), and the same at tv,
  5 in Phi_2(v) iff 3 in Phi_4(tv), and the same at tv,
for v that avoids the two anchor edges.  A drawn star is a relaxation.
"""
import itertools
import random
import sys
import time
from collections import Counter

import numpy as np

MODE = sys.argv[1]
NSAT = int(sys.argv[2])
NCASES = int(sys.argv[3]) if len(sys.argv) > 3 else 1
SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 1

TW = lambda z: z ^ 1


def tw_mask(m):
    return ((m & 0x5555) << 1) | ((m >> 1) & 0x5555)


def bits(mask):
    out = []
    while mask:
        b = mask & -mask
        out.append(b.bit_length() - 1)
        mask ^= b
    return out


def meets(vmask, edge):
    e = 2 * edge
    return ((vmask >> e) & 1) or ((vmask >> (e + 1)) & 1)


def rand_fpf(points, rng):
    pts = points[:]
    rng.shuffle(pts)
    inv = {}
    for i in range(0, len(pts), 2):
        inv[pts[i]] = pts[i + 1]
        inv[pts[i + 1]] = pts[i]
    return inv


def draw_at(rng, anchor_edge, twin_edges):
    """mu, nu at the even point of anchor_edge, twin on each edge in twin_edges."""
    mu, nu = {}, {}
    forced = set(twin_edges)
    for s in twin_edges:
        mu[2 * s] = 2 * s + 1
        mu[2 * s + 1] = 2 * s
        nu[2 * s] = 2 * s + 1
        nu[2 * s + 1] = 2 * s
    free = [z for z in range(14) if z // 2 != anchor_edge and z // 2 not in forced]
    mu.update(rand_fpf(free, rng))
    nu.update(rand_fpf(free, rng))
    return mu, nu


def draw_anchor0(rng, nsat):
    """Same rejection as two_anchor.py: no extra kind-2 pair through edge 0."""
    out = list(range(2 * (nsat + 1), 14))
    sat = tuple(range(1, nsat + 1))
    while True:
        mu = rand_fpf(out, rng)
        nu = rand_fpf(out, rng)
        if any(mu[2 * s] == 2 * s + 1 and nu[2 * s] == 2 * s + 1
               for s in range(nsat + 1, 7)):
            continue
        for s in sat:
            mu[2 * s] = 2 * s + 1
            mu[2 * s + 1] = 2 * s
            nu[2 * s] = 2 * s + 1
            nu[2 * s + 1] = 2 * s
        return mu, nu


def far_orbits(avoid):
    pts = [z for z in range(14) if z // 2 not in avoid]
    out = []
    for a, b in itertools.combinations(pts, 2):
        if a // 2 != b // 2 and (a % 2 == 0):
            out.append((a, b))
    return out


def good_pairs(mu, points):
    out = []
    for a, b in itertools.combinations(points, 2):
        if mu[a] != b:
            out.append((1 << a) | (1 << b))
    return out


def n_letter(A, B, s):
    e = 2 * s
    return ((A >> e) & 1) + ((A >> (e + 1)) & 1) + ((B >> e) & 1) + ((B >> (e + 1)) & 1)


def letter_ok(vmask, A, B, sat):
    for s in sat:
        n = n_letter(A, B, s)
        if meets(vmask, s):
            if n:
                return False
        elif n != 1:
            return False
    return True


def build_options(mu, nu, anchor_edge, sat):
    points = [z for z in range(14) if z // 2 != anchor_edge]
    good = good_pairs(mu, points)
    orbs = far_orbits({anchor_edge})
    opts = []
    for oi, (a, b) in enumerate(orbs):
        v = (1 << a) | (1 << b)
        for A in good:
            for B in good:
                if letter_ok(v, A, B, sat):
                    opts.append((oi, v, tw_mask(v), A, B))
    return opts, orbs, good, points


class Rows:
    def __init__(self):
        self.fam = []
        self.rhs = []
        self.cols = []
        self.vals = []
        self.note = []
        self.nvar = 0

    def add_vars(self, n):
        base = self.nvar
        self.nvar += n
        return base

    def add(self, fam, rhs, note=""):
        self.fam.append(fam)
        self.rhs.append(int(rhs))
        self.cols.append([])
        self.vals.append([])
        self.note.append(note)
        return len(self.fam) - 1

    def acc(self, r, c, v):
        if v:
            self.cols[r].append(c)
            self.vals[r].append(int(v))


def fill_anchor(rows, opts, orbs, mu, nu, points, good, base, tag, anchor_edge):
    orbit_row = [rows.add(f"{tag}.orbit", 1) for _ in orbs]
    a_row = {S: rows.add(f"{tag}.A", 1, note=f"{tag}.A {sorted(bits(S))}") for S in good}
    b_row = {}
    for a in points:
        for x in points:
            if a // 2 == x // 2:
                continue
            rhs = 2 - int(mu[x] == a) - int(nu[x] == TW(a))
            b_row[(a, x)] = rows.add(f"{tag}.B", rhs, note=f"{tag}.B a={a} x={x} rhs={rhs}")
    bov = {}
    btw = {}
    for a in points:
        bov[a] = rows.add(f"{tag}.Bov", 1 - int(nu[a] == TW(a)))
        btw[a] = rows.add(f"{tag}.Btw", 1 - int(mu[a] == TW(a)))
    beta = {z: TW(nu[z]) for z in points}
    binv = {w: nu[TW(w)] for w in points}
    mu1 = {w: TW(mu[TW(w)]) for w in points}
    c4 = {}
    for u in points:
        for w in points:
            if w // 2 == u // 2 and w != u:
                rhs = 2 - 2 * int(mu[u] == nu[u])
            elif w == beta[u]:
                rhs = 1 - int(u == w)
            else:
                rhs = 2 - int(u == w) - int(mu[u] == binv[w]) - int(beta[u] == mu1[w])
            c4[(u, w)] = rows.add(f"{tag}.C4", rhs)
    cap_rows = []
    for s in range(7):
        if s == anchor_edge:
            continue
        e, o = 2 * s, 2 * s + 1
        if e not in mu or o not in mu:
            continue
        q0s = int(mu[e] == o) + int(nu[e] == o)
        s0 = sum((int(mu[u] == e) + int(nu[u] == e)) * (int(mu[u] == o) + int(nu[u] == o))
                 for u in points)
        cap_rows.append((s, e, o, rows.add(f"{tag}.cap", (2 - q0s - s0) & 1)))

    for j, (oi, v, tv, A, B) in enumerate(opts):
        col = base + j
        rows.acc(orbit_row[oi], col, 1)
        rows.acc(a_row[A], col, 1)
        rows.acc(a_row[B], col, 1)
        tA, tB = tw_mask(A), tw_mask(B)
        for umask, P, Q in ((v, A, tB), (tv, B, tA)):
            ub, pb, qb = bits(umask), bits(P), bits(Q)
            for a in ub:
                if (P >> a) & 1:
                    rows.acc(bov[a], col, 1)
                if (P >> TW(a)) & 1:
                    rows.acc(btw[a], col, 1)
                for x in pb:
                    if a // 2 != x // 2:
                        rows.acc(b_row[(a, x)], col, 1)
            for u in pb:
                for w in qb:
                    rows.acc(c4[(u, w)], col, 1)
        for s, e, o, r in cap_rows:
            qe = ((A >> e) & 1) + ((B >> e) & 1)
            qo = ((A >> o) & 1) + ((B >> o) & 1)
            if (qe * qo) & 1:
                rows.acc(r, col, 1)


def index_by_v(opts):
    pos = {}
    for j, opt in enumerate(opts):
        pos.setdefault(opt[1], []).append(j)
    return pos


def add_links(rows, fam, opts_a, base_a, idx_a, opts_b, base_b, idx_b, specs, avoid):
    n = 0
    for vmask, js_a in idx_a.items():
        if any(meets(vmask, e) for e in avoid):
            continue
        js_b = idx_b.get(vmask)
        if js_b is None:
            raise SystemExit(f"orbit missing on the second anchor, family {fam}")
        for (pa, sa), (pb, sb) in specs:
            r = rows.add(fam, 0)
            for j in js_a:
                mask = opts_a[j][3] if sa == "A" else opts_a[j][4]
                if (mask >> pa) & 1:
                    rows.acc(r, base_a + j, 1)
            for j in js_b:
                mask = opts_b[j][3] if sb == "A" else opts_b[j][4]
                if (mask >> pb) & 1:
                    rows.acc(r, base_b + j, -1)
            n += 1
    return n


def add_degree(rows, opts2, base2, idx2, a_base, d_orbs):
    """deg_D(v) = 2 + n_12(v), n_12 read off Phi_2.  Same row as two_anchor.py."""
    index = {((1 << a) | (1 << b)): i for i, (a, b) in enumerate(d_orbs)}
    n_orb = len(d_orbs)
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

    for vmask, i in index.items():
        coef_cols = bits_of(i)
        r = rows.add("deg", 2)
        for c in coef_cols:
            rows.acc(r, c, 1)
        for j in idx2.get(vmask, []):
            A, B = opts2[j][3], opts2[j][4]
            n12 = ((A >> 4) & 1) + ((A >> 5) & 1) + ((B >> 4) & 1) + ((B >> 5) & 1)
            if n12:
                rows.acc(r, base2 + j, -n12)
    return n_bits, pair_no


def gf2_eliminate(rows):
    nvar = rows.nvar
    words = (nvar + 63) // 64
    nsrc = (len(rows.fam) + 63) // 64
    piv = {}
    for i in range(len(rows.fam)):
        cur = np.zeros(words, dtype=np.uint64)
        for c, v in zip(rows.cols[i], rows.vals[i]):
            if v & 1:
                cur[c >> 6] ^= np.uint64(1) << np.uint64(c & 63)
        cr = rows.rhs[i] & 1
        src = np.zeros(nsrc, dtype=np.uint64)
        src[i >> 6] = np.uint64(1) << np.uint64(i & 63)
        while True:
            nz = int(np.flatnonzero(cur)[0]) if cur.any() else -1
            if nz < 0:
                if cr == 1:
                    cert = []
                    for w, word in enumerate(src):
                        word = int(word)
                        while word:
                            b = word & -word
                            cert.append(w * 64 + b.bit_length() - 1)
                            word ^= b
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
                piv[key] = (cur.copy(), cr, src.copy())
                break
    return "consistent", len(piv), None


def report_cert(rows, cert):
    fam = Counter(rows.fam[i] for i in cert)
    acc = {}
    rhs = 0
    for i in cert:
        rhs += rows.rhs[i]
        local = {}
        for c, v in zip(rows.cols[i], rows.vals[i]):
            local[c] = local.get(c, 0) + v
        for c, v in local.items():
            acc[c] = acc.get(c, 0) + v
    odd = sum(1 for v in acc.values() if v & 1)
    print(f"  certificate rows {len(cert)} families {dict(fam)}", flush=True)
    print(f"  re-sum: odd coefficients {odd}, rhs {rhs}, rhs mod 2 = {rhs & 1}", flush=True)
    for i in cert:
        if rows.note[i]:
            print(f"    {rows.note[i]}", flush=True)
    return odd, rhs


def family_counts(rows):
    return dict(Counter(rows.fam))


def build_system(mu0, nu0, mu2, nu2, mu4, nu4, sat0, sat2, sat4, with_degree, with_cap):
    t0 = time.time()
    opts0, orbs0, good0, pts0 = build_options(mu0, nu0, 0, sat0)
    rows = Rows()
    b0 = rows.add_vars(len(opts0))
    fill_anchor(rows, opts0, orbs0, mu0, nu0, pts0, good0, b0, "a0", 0)
    extra = f"a0 vars {len(opts0)}"
    anchors = {"a0": (opts0, b0)}
    if mu2 is None:
        if not with_cap:
            drop_cap(rows)
        print(f"  build {time.time()-t0:.1f}s vars {rows.nvar} {extra} rows {len(rows.fam)} "
              f"{family_counts(rows)}", flush=True)
        return rows, anchors, None
    opts2, orbs2, good2, pts2 = build_options(mu2, nu2, 1, sat2)
    opts4, orbs4, good4, pts4 = build_options(mu4, nu4, 2, sat4)
    b2 = rows.add_vars(len(opts2))
    b4 = rows.add_vars(len(opts4))
    fill_anchor(rows, opts2, orbs2, mu2, nu2, pts2, good2, b2, "a2", 1)
    fill_anchor(rows, opts4, orbs4, mu4, nu4, pts4, good4, b4, "a4", 2)
    idx0, idx2, idx4 = index_by_v(opts0), index_by_v(opts2), index_by_v(opts4)
    n02 = add_links(rows, "cross02", opts0, b0, idx0, opts2, b2, idx2,
                    [((2, "A"), (0, "A")), ((2, "B"), (0, "B")),
                     ((3, "A"), (1, "B")), ((3, "B"), (1, "A"))],
                    (0, 1))
    n04 = add_links(rows, "cross04", opts0, b0, idx0, opts4, b4, idx4,
                    [((4, "A"), (0, "A")), ((4, "B"), (0, "B"))],
                    (0, 2))
    n24 = add_links(rows, "cross24", opts2, b2, idx2, opts4, b4, idx4,
                    [((4, "A"), (2, "A")), ((4, "B"), (2, "B"))],
                    (1, 2))
    # Odd point 5, read by flip off anchors 0 and 2.
    f04 = add_links(rows, "flip5", opts0, b0, idx0, opts4, b4, idx4,
                    [((5, "A"), (1, "B")), ((5, "B"), (1, "A"))],
                    (0, 2))
    f24 = add_links(rows, "flip5", opts2, b2, idx2, opts4, b4, idx4,
                    [((5, "A"), (3, "B")), ((5, "B"), (3, "A"))],
                    (1, 2))
    extra += (f", a2 vars {len(opts2)}, a4 vars {len(opts4)}, "
              f"cross02 {n02}, cross04 {n04}, cross24 {n24}, flip5 {f04 + f24}")
    adj = None
    if with_degree:
        d_orbs = far_orbits({0, 1, 2})
        a_base = rows.nvar
        nbits, pair_no = add_degree(rows, opts2, b2, idx2, a_base, d_orbs)
        rows.nvar += nbits
        extra += f", adj bits {nbits}, deg orbits {len(d_orbs)}"
        adj = (d_orbs, a_base, pair_no, idx0, opts0, b0)
    if not with_cap:
        drop_cap(rows)
    anchors = {"a0": (opts0, b0), "a2": (opts2, b2), "a4": (opts4, b4)}
    print(f"  build {time.time()-t0:.1f}s vars {rows.nvar} {extra} rows {len(rows.fam)} "
          f"{family_counts(rows)}", flush=True)
    return rows, anchors, adj


def drop_cap(rows):
    """Remove capacity rows.  They are a mod-2 parity, not an integer row."""
    keep = [i for i, f in enumerate(rows.fam) if not f.endswith(".cap")]
    rows.fam = [rows.fam[i] for i in keep]
    rows.rhs = [rows.rhs[i] for i in keep]
    rows.cols = [rows.cols[i] for i in keep]
    rows.vals = [rows.vals[i] for i in keep]
    rows.note = [rows.note[i] for i in keep]


def solve_gf2(rows):
    t1 = time.time()
    verdict, rank, cert = gf2_eliminate(rows)
    print(f"  GF(2) {verdict} rank {rank} in {time.time()-t1:.1f}s", flush=True)
    if cert is not None:
        report_cert(rows, cert)
    return verdict


def combined_coef(cols, vals):
    acc = {}
    for c, v in zip(cols, vals):
        acc[c] = acc.get(c, 0) + v
    return {c: v for c, v in acc.items() if v}


def to_csr(rows, nvar, ineq=None):
    import scipy.sparse as sp
    ri, ci, dat, rhs = [], [], [], []
    for r in range(len(rows.fam)):
        acc = combined_coef(rows.cols[r], rows.vals[r])
        rhs.append(rows.rhs[r])
        for c, v in acc.items():
            ri.append(r)
            ci.append(c)
            dat.append(v)
    eq = sp.csr_matrix((dat, (ri, ci)), shape=(len(rows.fam), nvar))
    if not ineq:
        return eq, np.array(rhs, dtype=float), None, None
    ri, ci, dat, ub = [], [], [], []
    for r, (coef, b) in enumerate(ineq):
        ub.append(b)
        for c, v in coef.items():
            if v:
                ri.append(r)
                ci.append(c)
                dat.append(v)
    ubm = sp.csr_matrix((dat, (ri, ci)), shape=(len(ineq), nvar))
    return eq, np.array(rhs, dtype=float), ubm, np.array(ub, dtype=float)


LETTERS = (("F", 1), ("F", -1), ("P", 1), ("P", -1))
FLIP_LETTER = {("F", 1): ("P", -1), ("F", -1): ("P", 1),
               ("P", 1): ("F", -1), ("P", -1): ("F", 1)}


def letter_of(A, B, s):
    """Letter of the representative at edge s, read off (Phi, Phi o flip)."""
    e, o = 2 * s, 2 * s + 1
    if (A >> e) & 1:
        return ("F", 1)
    if (A >> o) & 1:
        return ("F", -1)
    if (B >> e) & 1:
        return ("P", -1)
    if (B >> o) & 1:
        return ("P", 1)
    return None


def pred(src, dst):
    """Equitable count in A_W.  Same position: 1.  Same sign: 1.  Opposite sign: 2."""
    if src[0] == dst[0]:
        return 1
    return 1 if src[1] == dst[1] else 2


def letter_inequalities(rows, anchors, adj):
    """Products y = a * ell for D-neighbours, and the D-count upper bound.

    The bound is the equitable number on all of W.  D is a subset of W, so the
    number of D-neighbours in a letter class is at most that number.  The three
    inequalities on y are the linearization in note 16 §3.  ell is the sum of
    the anchor-0 option indicators of that letter.  Edges 1 and 2 only: those
    are the kind-2 pairs through edge 0.
    """
    d_orbs, a_base, pair_no, idx0, opts0, b0 = adj
    n_orb = len(d_orbs)
    masks = [(1 << a) | (1 << b) for a, b in d_orbs]
    # ell[i][s][L] = list of global columns
    ell = []
    for i, vmask in enumerate(masks):
        by = {s: {L: [] for L in LETTERS} for s in (1, 2)}
        for j in idx0[vmask]:
            A, B = opts0[j][3], opts0[j][4]
            for s in (1, 2):
                L = letter_of(A, B, s)
                if L is not None:
                    by[s][L].append(b0 + j)
        ell.append(by)
    # one product variable per (pair, bit, edge, letter of a named end)
    y_index = {}
    y0 = rows.nvar
    n_y = 0
    for i in range(n_orb):
        for j in range(i + 1, n_orb):
            p = pair_no[(i, j)]
            for bit in (0, 1):
                for s in (1, 2):
                    for end in (i, j):
                        for L in LETTERS:
                            y_index[(i, j, bit, s, end, L)] = y0 + n_y
                            n_y += 1
    rows.nvar += n_y
    ineq = []

    def add_ub(coef, b):
        ineq.append((coef, b))

    for key, y in y_index.items():
        i, j, bit, s, end, L = key
        p = pair_no[(i, j)]
        a = a_base + 2 * p + bit
        # y <= a, y <= ell, y >= a + ell - 1
        add_ub({y: 1, a: -1}, 0)
        coef = {y: 1}
        for c in ell[end][s][L]:
            coef[c] = coef.get(c, 0) - 1
        add_ub(coef, 0)
        coef = {y: -1, a: 1}
        for c in ell[end][s][L]:
            coef[c] = coef.get(c, 0) + 1
        add_ub(coef, 1)
    # D-neighbour count in class L is at most the W-count, which depends on the
    # letter of the observer.
    n_count = 0
    for i in range(n_orb):
        for s in (1, 2):
            for L in LETTERS:
                coef = {}
                for j in range(n_orb):
                    if j == i:
                        continue
                    a, b = (i, j) if i < j else (j, i)
                    # bit 0: neighbour is the other representative
                    y = y_index[(a, b, 0, s, j, L)]
                    coef[y] = coef.get(y, 0) + 1
                    # bit 1: neighbour is the flip, whose letter is FLIP(letter of rep)
                    y = y_index[(a, b, 1, s, j, FLIP_LETTER[L])]
                    coef[y] = coef.get(y, 0) + 1
                for src in LETTERS:
                    k = pred(src, L)
                    for c in ell[i][s][src]:
                        coef[c] = coef.get(c, 0) - k
                add_ub(coef, 0)
                n_count += 1
    print(f"  letter products {n_y}, product inequalities {3 * n_y}, "
          f"count inequalities {n_count}", flush=True)
    return ineq


def solve_lp(rows, ineq, tlim):
    from scipy.optimize import linprog
    t0 = time.time()
    eq, beq, ub, bub = to_csr(rows, rows.nvar, ineq)
    print(f"  LP matrix eq {eq.shape} ineq {None if ub is None else ub.shape} "
          f"build {time.time()-t0:.1f}s", flush=True)
    t1 = time.time()
    res = linprog(np.zeros(rows.nvar), A_ub=ub, b_ub=bub, A_eq=eq, b_eq=beq,
                  bounds=(0, 1), method="highs",
                  options={"time_limit": tlim, "presolve": True})
    msg = " ".join(res.message.split()) if res.message else ""
    print(f"  linprog status {res.status} {msg} {time.time()-t1:.1f}s "
          f"x_is_none {res.x is None}", flush=True)
    if res.x is not None:
        ax = eq @ res.x
        viol = float(np.max(np.abs(ax - beq)))
        if ub is not None:
            ux = ub @ res.x
            viol = max(viol, float(np.max(ux - bub)))
        frac = int(np.sum((res.x > 1e-6) & (res.x < 1 - 1e-6)))
        print(f"  linprog max residual {viol:.3e} fractional {frac} of {rows.nvar}",
              flush=True)
    return res.status


def saturation(mode, nsat):
    if mode == "tri":
        # {0,1}, {0,2}, {1,2}.  Not NSAT = 3.
        return (1, 2), (0, 2), (0, 1), (0,), (2,), (0, 1)
    sat0 = tuple(range(1, nsat + 1))
    return sat0, (0,), (0,), sat0, (), ()


def main():
    rng = random.Random(SEED)
    for t in range(NCASES):
        if MODE == "tri":
            mu0, nu0 = draw_anchor0(rng, 2)
            mu2, nu2 = draw_at(rng, 1, (0, 2))
            mu4, nu4 = draw_at(rng, 2, (0, 1))
            print(f"case {t} tri mu0 {[mu0[z] for z in range(2, 14)]}", flush=True)
            dom2 = [z for z in range(14) if z // 2 != 1]
            dom4 = [z for z in range(14) if z // 2 != 2]
            print(f"  mu2 {[mu2[z] for z in dom2]} mu4 {[mu4[z] for z in dom4]}", flush=True)
        else:
            mu0, nu0 = draw_anchor0(rng, NSAT)
            print(f"case {t} NSAT {NSAT} mu0 {[mu0[z] for z in range(2, 14)]}", flush=True)
            if MODE == "a0":
                mu2 = nu2 = mu4 = nu4 = None
            else:
                mu2, nu2 = draw_at(rng, 1, (0,))
                mu4, nu4 = draw_at(rng, 2, (0,))
                dom2 = [z for z in range(14) if z // 2 != 1]
                dom4 = [z for z in range(14) if z // 2 != 2]
                print(f"  mu2 {[mu2[z] for z in dom2]} mu4 {[mu4[z] for z in dom4]}", flush=True)
                c24 = (nu2[4] == 5) == (mu4[2] == 3)
                c42 = (nu4[2] == 3) == (mu2[4] == 5)
                print(f"  cross 2-4 free: nu2(4)=5 iff mu4(2)=3 -> {c24}; "
                      f"nu4(2)=3 iff mu2(4)=5 -> {c42}", flush=True)
        sat0, sat2, sat4, twin0, twin2, twin4 = saturation(MODE, NSAT if MODE != "tri" else 2)
        if MODE != "a0":
            assert mu0[2] == 3 and nu0[2] == 3
            assert mu0[4] == 5 and nu0[4] == 5
            assert mu2[0] == 1 and nu2[0] == 1
            assert mu4[0] == 1 and nu4[0] == 1
            assert (nu0[2] == TW(2)) == (mu2[0] == TW(0))
            assert (nu2[0] == TW(0)) == (mu0[2] == TW(2))
            assert (nu0[4] == TW(4)) == (mu4[0] == TW(0))
            assert (nu4[0] == TW(0)) == (mu0[4] == TW(4))
            if MODE == "tri":
                assert mu2[4] == 5 and nu2[4] == 5
                assert mu4[2] == 3 and nu4[2] == 3
                assert (nu2[4] == TW(4)) == (mu4[2] == TW(2))
                assert (nu4[2] == TW(2)) == (mu2[4] == TW(4))
        with_degree = MODE in ("gf2d", "tri", "lp", "letters")
        with_cap = MODE in ("a0", "gf2", "gf2d", "tri")
        rows, anchors, adj = build_system(
            mu0, nu0, mu2, nu2, mu4, nu4, sat0, sat2, sat4, with_degree, with_cap)
        if MODE in ("a0", "gf2", "gf2d", "tri"):
            solve_gf2(rows)
        elif MODE == "lp":
            solve_lp(rows, None, tlim=90.0)
        elif MODE == "letters":
            ineq = letter_inequalities(rows, anchors, adj)
            solve_lp(rows, ineq, tlim=90.0)
        else:
            raise SystemExit(f"unknown mode {MODE}")


if __name__ == "__main__":
    main()
