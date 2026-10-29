"""Multi-anchor orbit-option systems with jointly consistent stars.  EXPLORED.

  python3 -I global_anchor.py MODE KSPEC ANCHORS NCASES SEED [TLIM]

KSPEC   kind-2 edge-pairs, e.g. 01,02 (edge 0 of K-degree 2), 01 (one edge-pair),
        01,02,03 (positive control: Theorem P' says no residual).
ANCHORS matching edges whose even point is an anchor, e.g. 0 or 0,1 or all.

Differences from scripts/z2_q0_kdeg2/three_anchor.py (notes 16, 19):
  * The stars at all 14 points are drawn jointly.  For each ordered pair of edges
    (i, j) a bit a(i, j) = [mu_{2i} is the twin map on E_j]; kind 2 of {i, j} is
    a(i, j) = a(j, i) = 1.  Then nu_{2i} is the twin map on E_j iff a(j, i)
    (bit {2i,2j} ~ {2i+1,2j}), so every cross identity holds by construction.
    Odd stars by flip: mu_{p'}(x) = mu_p(x')', nu_{p'}(x) = nu_p(x')'.
  * Pins.  For an anchor u and v = {x, y} avoiding the edge of u, the bits of
    Phi_u(v) on the own edges of v are star data at x and y:
        x  in Phi_u(v)  iff  mu_x(u) = y        (bit {u,x} ~ {x,y})
        x' in Phi_u(v)  iff  nu_x(y) = u'       (bit {u,x'} ~ {x,y})
    Options that disagree are removed.  screen_pins.py checks these on the
    controls (k-general).
  * Cross links between every pair of anchors (both even points).

MODE
  pinrate  option counts per anchor after the pins; draws with an empty orbit
  gf2      rows mod 2 (orbit, Step A, Step B, B', C4, capacity, cross links)
  lc       anchor 0 only: rank over GF(2) and Q with and without the A_W
           letter-class rows (note 22 section 2), to test whether they are new
  lp       equality rows (no capacity), real relaxation, HiGHS
  milp     equality rows, 0-1 options, HiGHS milp, time limit TLIM
  aw       anchor 0: 0-1 solution of the one-point rows, then the A_W
           completion: degree 8 and INT (A_W C = 2J - C(I + A_N)) for that C
"""
import itertools
import random
import sys
import time
from collections import Counter

import numpy as np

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
    return (vmask >> (2 * edge)) & 3


def parse_k(spec):
    if spec in ("", "none", "-"):
        return set()
    out = set()
    for tok in spec.split(","):
        i, j = int(tok[0]), int(tok[1])
        out.add((min(i, j), max(i, j)))
    return out


# ---------------------------------------------------------------- stars

def matching_no_twin(points, rng, tries=200):
    if not points:
        return {}
    for _ in range(tries):
        pts = points[:]
        rng.shuffle(pts)
        ok = True
        inv = {}
        for i in range(0, len(pts), 2):
            x, y = pts[i], pts[i + 1]
            if x // 2 == y // 2:
                ok = False
                break
            inv[x], inv[y] = y, x
        if ok:
            return inv
    return None


def draw_skeleton(K, rng, p1):
    a = [[0] * 7 for _ in range(7)]
    for i in range(7):
        for j in range(i + 1, 7):
            if (i, j) in K:
                a[i][j] = a[j][i] = 1
                continue
            while True:
                x, y = int(rng.random() < p1), int(rng.random() < p1)
                if not (x and y):
                    break
            a[i][j], a[j][i] = x, y
    return a


def draw_stars(K, rng, p1=1 / 7):
    while True:
        a = draw_skeleton(K, rng, p1)
        stars = {}
        ok = True
        for e in range(7):
            mu, nu = {}, {}
            for j in range(7):
                if j == e:
                    continue
                if a[e][j]:
                    mu[2 * j], mu[2 * j + 1] = 2 * j + 1, 2 * j
                if a[j][e]:
                    nu[2 * j], nu[2 * j + 1] = 2 * j + 1, 2 * j
            rm = [z for z in range(14) if z // 2 != e and z not in mu]
            rn = [z for z in range(14) if z // 2 != e and z not in nu]
            m1, n1 = matching_no_twin(rm, rng), matching_no_twin(rn, rng)
            if m1 is None or n1 is None:
                ok = False
                break
            mu.update(m1)
            nu.update(n1)
            stars[2 * e] = (mu, nu)
        if not ok:
            continue
        for e in range(7):
            mu, nu = stars[2 * e]
            stars[2 * e + 1] = ({x: TW(mu[TW(x)]) for x in mu}, {x: TW(nu[TW(x)]) for x in nu})
        for p in range(14):
            for u in range(14):
                if p // 2 == u // 2:
                    continue
                assert (stars[p][1][u] == TW(u)) == (stars[u][0][p] == TW(p)), (p, u)
        return a, stars


def pin(stars, u, x, y, z):
    """[z in Phi_u({x, y})] for z on the edges of x and y."""
    if z == x:
        return stars[x][0][u] == y
    if z == TW(x):
        return stars[x][1][y] == TW(u)
    if z == y:
        return stars[y][0][u] == x
    if z == TW(y):
        return stars[y][1][x] == TW(u)
    raise ValueError


# ---------------------------------------------------------------- options

def far_orbits(avoid):
    pts = [z for z in range(14) if z // 2 not in avoid]
    return [(a, b) for a, b in itertools.combinations(pts, 2) if a // 2 != b // 2 and a % 2 == 0]


def n_letter(A, B, s):
    e = 2 * s
    return ((A >> e) & 1) + ((A >> (e + 1)) & 1) + ((B >> e) & 1) + ((B >> (e + 1)) & 1)


def build_options(stars, e, sat, use_pins=True):
    u = 2 * e
    mu = stars[u][0]
    points = [z for z in range(14) if z // 2 != e]
    good = [(1 << a) | (1 << b) for a, b in itertools.combinations(points, 2) if mu[a] != b]
    orbs = far_orbits({e})
    opts = []
    empty = 0
    for oi, (x, y) in enumerate(orbs):
        v = (1 << x) | (1 << y)
        tx, ty = TW(x), TW(y)
        own = (x, tx, y, ty)
        if use_pins:
            wa = sum(1 << z for z in own if pin(stars, u, x, y, z))
            wb = sum(1 << z for z in own if pin(stars, u, tx, ty, z))
            ownm = sum(1 << z for z in own)
            As = [A for A in good if A & ownm == wa]
            Bs = [B for B in good if B & ownm == wb]
        else:
            As = Bs = good
        n0 = len(opts)
        for A in As:
            for B in Bs:
                okl = True
                for s in sat:
                    n = n_letter(A, B, s)
                    if meets(v, s):
                        if n:
                            okl = False
                            break
                    elif n != 1:
                        okl = False
                        break
                if okl:
                    opts.append((oi, v, tw_mask(v), A, B))
        if len(opts) == n0:
            empty += 1
    return opts, orbs, good, points, empty


# ---------------------------------------------------------------- rows

class Rows:
    def __init__(self):
        self.fam, self.rhs, self.cols, self.vals, self.note = [], [], [], [], []
        self.nvar = 0

    def add_vars(self, n):
        b = self.nvar
        self.nvar += n
        return b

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

    def drop(self, pred):
        keep = [i for i, f in enumerate(self.fam) if not pred(f)]
        for name in ("fam", "rhs", "cols", "vals", "note"):
            setattr(self, name, [getattr(self, name)[i] for i in keep])


def fill_anchor(rows, opts, orbs, stars, e, points, good, base, tag):
    """One-point rows of q0_onepoint_deg2.py / three_anchor.py at anchor u = 2e."""
    mu, nu = stars[2 * e]
    orbit_row = [rows.add(f"{tag}.orbit", 1) for _ in orbs]
    a_row = {S: rows.add(f"{tag}.A", 1, note=f"{tag}.A {bits(S)}") for S in good}
    b_row = {}
    for a in points:
        for x in points:
            if a // 2 != x // 2:
                rhs = 2 - int(mu[x] == a) - int(nu[x] == TW(a))
                b_row[(a, x)] = rows.add(f"{tag}.B", rhs, note=f"{tag}.B a={a} x={x} rhs={rhs}")
    bov = {a: rows.add(f"{tag}.Bov", 1 - int(nu[a] == TW(a))) for a in points}
    btw = {a: rows.add(f"{tag}.Btw", 1 - int(mu[a] == TW(a))) for a in points}
    beta = {z: TW(nu[z]) for z in points}
    binv = {w: nu[TW(w)] for w in points}
    mu1 = {w: TW(mu[TW(w)]) for w in points}
    c4 = {}
    for x in points:
        for w in points:
            if w // 2 == x // 2 and w != x:
                rhs = 2 - 2 * int(mu[x] == nu[x])
            elif w == beta[x]:
                rhs = 1 - int(x == w)
            else:
                rhs = 2 - int(x == w) - int(mu[x] == binv[w]) - int(beta[x] == mu1[w])
            c4[(x, w)] = rows.add(f"{tag}.C4", rhs)
    cap = []
    for s in range(7):
        if s == e:
            continue
        ev, od = 2 * s, 2 * s + 1
        q0s = int(mu[ev] == od) + int(nu[ev] == od)
        s0 = sum((int(mu[z] == ev) + int(nu[z] == ev)) * (int(mu[z] == od) + int(nu[z] == od))
                 for z in points)
        cap.append((ev, od, rows.add(f"{tag}.cap", (2 - q0s - s0) & 1)))
    for j, (oi, v, tv, A, B) in enumerate(opts):
        col = base + j
        rows.acc(orbit_row[oi], col, 1)
        rows.acc(a_row[A], col, 1)
        rows.acc(a_row[B], col, 1)
        tA, tB = tw_mask(A), tw_mask(B)
        for umask, P, Q in ((v, A, tB), (tv, B, tA)):
            pb, qb = bits(P), bits(Q)
            for a in bits(umask):
                if (P >> a) & 1:
                    rows.acc(bov[a], col, 1)
                if (P >> TW(a)) & 1:
                    rows.acc(btw[a], col, 1)
                for x in pb:
                    if a // 2 != x // 2:
                        rows.acc(b_row[(a, x)], col, 1)
            for x in pb:
                for w in qb:
                    rows.acc(c4[(x, w)], col, 1)
        for ev, od, r in cap:
            qe = ((A >> ev) & 1) + ((B >> ev) & 1)
            qo = ((A >> od) & 1) + ((B >> od) & 1)
            if (qe * qo) & 1:
                rows.acc(r, col, 1)


def add_links(rows, e1, opts1, base1, e2, opts2, base2):
    u1, u2 = 2 * e1, 2 * e2
    idx2 = {}
    for j, o in enumerate(opts2):
        idx2.setdefault(o[1], []).append(j)
    idx1 = {}
    for j, o in enumerate(opts1):
        idx1.setdefault(o[1], []).append(j)
    specs = [((u2, 3), (u1, 3)), ((u2, 4), (u1, 4)), ((u2 + 1, 3), (u1 + 1, 4)), ((u2 + 1, 4), (u1 + 1, 3))]
    n = 0
    for vmask, js1 in idx1.items():
        if meets(vmask, e1) or meets(vmask, e2):
            continue
        js2 = idx2[vmask]
        for (p1, f1), (p2, f2) in specs:
            r = rows.add(f"x{e1}{e2}", 0)
            for j in js1:
                if (opts1[j][f1] >> p1) & 1:
                    rows.acc(r, base1 + j, 1)
            for j in js2:
                if (opts2[j][f2] >> p2) & 1:
                    rows.acc(r, base2 + j, -1)
            n += 1
    return n


def gf2_eliminate(rows):
    """Row reduction mod 2 with Python integers; returns verdict, rank, certificate rows."""
    piv = {}
    for i in range(len(rows.fam)):
        cur = 0
        for c, v in zip(rows.cols[i], rows.vals[i]):
            if v & 1:
                cur ^= 1 << c
        cr = rows.rhs[i] & 1
        src = 1 << i
        while cur:
            pb = (cur & -cur).bit_length() - 1
            if pb in piv:
                pv, pr, ps = piv[pb]
                cur ^= pv
                cr ^= pr
                src ^= ps
            else:
                piv[pb] = (cur, cr, src)
                break
        if cur == 0 and cr == 1:
            return "INCONSISTENT", len(piv), bits_big(src)
    return "consistent", len(piv), None


def bits_big(x):
    out = []
    i = 0
    while x:
        if x & 1:
            out.append(i)
        x >>= 1
        i += 1
    return out


def report_cert(rows, cert):
    fam = Counter(rows.fam[i] for i in cert)
    acc = Counter()
    rhs = 0
    for i in cert:
        rhs += rows.rhs[i]
        for c, v in zip(rows.cols[i], rows.vals[i]):
            acc[c] += v
    odd = sum(1 for v in acc.values() if v & 1)
    print(f"  certificate rows {len(cert)} families {dict(fam)}", flush=True)
    print(f"  re-sum over Z: odd coefficients {odd}, rhs {rhs}", flush=True)
    for i in cert:
        if rows.note[i]:
            print(f"    {rows.note[i]}", flush=True)


# ---------------------------------------------------------------- builders

def sat_of(K, e):
    return tuple(sorted(j for j in range(7) if j != e and (min(e, j), max(e, j)) in K))


def build(K, stars, anchors, use_pins=True):
    rows = Rows()
    data = {}
    info = []
    for e in anchors:
        opts, orbs, good, points, empty = build_options(stars, e, sat_of(K, e), use_pins)
        if empty:
            return None, None, f"anchor {e}: {empty} orbits without an option"
        b = rows.add_vars(len(opts))
        fill_anchor(rows, opts, orbs, stars, e, points, good, b, f"a{e}")
        data[e] = (opts, b, orbs)
        info.append(f"a{e}:{len(opts)}")
    nl = 0
    for e1, e2 in itertools.combinations(anchors, 2):
        nl += add_links(rows, e1, data[e1][0], data[e1][1], e2, data[e2][0], data[e2][1])
    return rows, data, " ".join(info) + f" links {nl}"


def star_line(a, stars):
    kk = "".join(str(a[i][j]) for i in range(7) for j in range(7) if i != j)
    mu0 = [stars[0][0][z] for z in range(2, 14)]
    nu0 = [stars[0][1][z] for z in range(2, 14)]
    return f"a {kk} mu0 {mu0} nu0 {nu0}"


# ---------------------------------------------------------------- A_W letter classes

def columns(e=0):
    pts = [z for z in range(14) if z // 2 != e]
    return [("a", z) for z in pts] + [("0", z) for z in pts] + [("1", z) for z in pts]


def a_n(stars, e=0):
    u = 2 * e
    mu, nu = stars[u]
    cols = columns(e)
    ix = {c: i for i, c in enumerate(cols)}
    n = len(cols)
    M = np.zeros((n, n), dtype=np.int64)

    def link(c1, c2):
        M[ix[c1], ix[c2]] = M[ix[c2], ix[c1]] = 1

    for _, z in cols[:12]:
        link(("a", z), ("a", TW(z)))
        link(("a", z), ("0", z))
        link(("a", z), ("1", z))
        link(("0", z), ("0", mu[z]))
        link(("1", z), ("1", TW(mu[TW(z)])))
        link(("0", z), ("1", TW(nu[z])))
    assert (M.sum(axis=1) == 3).all(), "A_N is not cubic"
    return cols, ix, M


def c_rows(opt):
    """C rows (over the 36 columns) of v and tv for one option."""
    oi, v, tv, A, B = opt
    tA, tB = tw_mask(A), tw_mask(B)
    out = []
    for w, P, Q in ((v, A, tB), (tv, B, tA)):
        r = np.zeros(36, dtype=np.int64)
        for z in bits(w):
            r[z - 2] = 1
        for z in bits(P):
            r[12 + z - 2] = 1
        for z in bits(Q):
            r[24 + z - 2] = 1
        out.append(r)
    return out


def add_letter_class_rows(rows, stars, K, opts, base):
    cols, ix, AN = a_n(stars, 0)
    n = 0
    for s in sat_of(K, 0):
        H = [ix[(t, z)] for t in ("a", "0", "1") for z in (2 * s, 2 * s + 1)]
        P = AN[np.ix_(H, H)]
        assert (P.sum(axis=1) == 3).all(), "prism not cubic"
        Mh = 2 - np.eye(6, dtype=np.int64) - P
        new = {(hi, y): rows.add(f"LC{s}", 0) for hi in range(6) for y in range(36)}
        for j, opt in enumerate(opts):
            for r in c_rows(opt):
                R = 2 - r - r @ AN
                left = Mh @ r[H]            # sum_h' M[h][h'] C(w,h')
                for hi in range(6):
                    coef = left[hi] * r - r[H[hi]] * R
                    for y in np.flatnonzero(coef):
                        rows.acc(new[(hi, y)], base + j, int(coef[y]))
        n += len(new)
    return n


# ---------------------------------------------------------------- HiGHS

def to_csr(rows):
    import scipy.sparse as sp
    ri, ci, dat = [], [], []
    for r in range(len(rows.fam)):
        acc = Counter()
        for c, v in zip(rows.cols[r], rows.vals[r]):
            acc[c] += v
        for c, v in acc.items():
            if v:
                ri.append(r)
                ci.append(c)
                dat.append(v)
    return sp.csr_matrix((dat, (ri, ci)), shape=(len(rows.fam), rows.nvar)), np.array(rows.rhs, dtype=float)


def solve_milp(rows, tlim, integral=True):
    from scipy.optimize import milp, LinearConstraint, Bounds
    A, b = to_csr(rows)
    t0 = time.time()
    res = milp(np.zeros(rows.nvar), constraints=[LinearConstraint(A, b, b)],
               integrality=np.ones(rows.nvar) if integral else np.zeros(rows.nvar),
               bounds=Bounds(0, 1), options={"time_limit": tlim, "presolve": True})
    print(f"  milp integral={integral} status {res.status} ({res.message}) {time.time()-t0:.1f}s",
          flush=True)
    return res


def farkas(rows, tlim):
    """Sparse Farkas certificate for {x >= 0 : A x = b}: min |y|_1, A^T y >= 0, b^T y = -1.
    Upper bounds x <= 1 are implied by the orbit rows, so x >= 0 is enough."""
    from scipy.optimize import linprog
    import scipy.sparse as sp
    A, b = to_csr(rows)
    m, n = A.shape
    # y = yp - ym, yp, ym >= 0
    AT = A.T.tocsr()
    Aub = sp.hstack([-AT, AT]).tocsr()            # -(A^T y) <= 0
    Aeq = sp.csr_matrix(np.concatenate([b, -b]).reshape(1, -1))
    t0 = time.time()
    res = linprog(np.ones(2 * m), A_ub=Aub, b_ub=np.zeros(n), A_eq=Aeq, b_eq=[-1.0],
                  bounds=(0, None), method="highs", options={"time_limit": tlim})
    print(f"  farkas LP status {res.status} {time.time()-t0:.1f}s", flush=True)
    if res.x is None:
        return None
    y = res.x[:m] - res.x[m:]
    nz = np.flatnonzero(np.abs(y) > 1e-9)
    fam = Counter(rows.fam[i] for i in nz)
    scale = 1 / min(abs(y[i]) for i in nz)
    print(f"  certificate rows {len(nz)} families {dict(fam)} |y|_1 {np.abs(y).sum():.4f}", flush=True)
    for i in nz:
        print(f"    {y[i]*scale:+.3f}  {rows.fam[i]}  rhs {rows.rhs[i]}  {rows.note[i]}", flush=True)
    return y


def aw_completion(stars, opts, x, tlim, lm_rounds):
    """Given a 0-1 one-point solution, look for A_W: 0-1, flip-invariant,
    degree 8, A_W C = 2J - C(I + A_N).  Then check lambda/mu inside W."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    import scipy.sparse as sp
    cols, ix, AN = a_n(stars, 0)
    chosen = {}
    for j in np.flatnonzero(x > 0.5):
        chosen[opts[j][0]] = opts[j]
    norb = len(chosen)
    reps = [chosen[o][1] for o in range(norb)]
    C = np.zeros((2 * norb, 36), dtype=np.int64)   # row 2o: rep, 2o+1: flip
    for o in range(norb):
        r0, r1 = c_rows(chosen[o])
        C[2 * o], C[2 * o + 1] = r0, r1
    R = 2 - C - C @ AN
    pairs = [(i, j) for i in range(norb) for j in range(i + 1, norb)]
    pn = {p: k for k, p in enumerate(pairs)}
    nv = 2 * len(pairs)

    def var(vi, wi):
        """variable index and sign-free for a(vertex vi, vertex wi), vertices 2o+f."""
        o1, f1 = divmod(vi, 2)
        o2, f2 = divmod(wi, 2)
        if o1 == o2:
            return None
        if o1 > o2:
            o1, f1, o2, f2 = o2, f2, o1, f1
        return 2 * pn[(o1, o2)] + (f1 ^ f2)

    ri, ci, dat, lo = [], [], [], []
    r = 0
    for o in range(norb):
        vi = 2 * o
        for y in range(37):
            for wi in range(2 * norb):
                k = var(vi, wi)
                if k is None:
                    continue
                c = 1 if y == 36 else C[wi, y]
                if c:
                    ri.append(r)
                    ci.append(k)
                    dat.append(c)
            lo.append(8 if y == 36 else R[vi, y])
            r += 1
    Aeq = sp.csr_matrix((dat, (ri, ci)), shape=(r, nv))
    b = np.array(lo, dtype=float)
    cuts = []
    for rnd in range(lm_rounds):
        cons = [LinearConstraint(Aeq, b, b)]
        for cut in cuts:
            cons.append(cut)
        t0 = time.time()
        res = milp(np.zeros(nv), constraints=cons, integrality=np.ones(nv), bounds=Bounds(0, 1),
                   options={"time_limit": tlim, "presolve": True})
        print(f"    A_W round {rnd}: status {res.status} ({res.message}) {time.time()-t0:.1f}s",
              flush=True)
        if res.x is None:
            return "no A_W" if res.status == 2 else "A_W undecided"
        a = np.round(res.x).astype(int)
        AW = np.zeros((2 * norb, 2 * norb), dtype=np.int64)
        for vi in range(2 * norb):
            for wi in range(2 * norb):
                k = var(vi, wi)
                if k is not None:
                    AW[vi, wi] = a[k]
        assert (AW == AW.T).all()
        A2 = AW @ AW
        want = np.where(AW == 1, 1, 2) - C @ C.T
        np.fill_diagonal(want, 8)
        bad = int(np.sum(A2 != want))
        print(f"    A_W found; lambda/mu inside W violated in {bad} ordered pairs", flush=True)
        if bad == 0:
            return "A_W found, lambda/mu hold"
        ones = np.flatnonzero(a == 1)
        row = np.zeros(nv)
        row[ones] = 1
        cuts.append(LinearConstraint(row.reshape(1, -1), -np.inf, len(ones) - 1))
    return "A_W found, lambda/mu fail on every round tried"


# ---------------------------------------------------------------- main

def main():
    mode, kspec, aspec = sys.argv[1], sys.argv[2], sys.argv[3]
    ncases = int(sys.argv[4])
    seed = int(sys.argv[5])
    tlim = float(sys.argv[6]) if len(sys.argv) > 6 else 60.0
    K = parse_k(kspec)
    anchors = list(range(7)) if aspec == "all" else [int(t) for t in aspec.split(",")]
    rng = random.Random(seed)
    tally = Counter()
    for case in range(ncases):
        rejected = 0
        while True:
            a, stars = draw_stars(K, rng)
            if all(build_options(stars, e, sat_of(K, e))[4] == 0 for e in range(7)):
                break
            rejected += 1
        tally["rejected draws"] += rejected
        print(f"case {case} K {sorted(K)} anchors {anchors} rejected {rejected} {star_line(a, stars)}",
              flush=True)
        t0 = time.time()
        rows, data, info = build(K, stars, anchors)
        if rows is None:
            print(f"  pins leave an empty orbit: {info}", flush=True)
            tally["empty"] += 1
            continue
        print(f"  build {time.time()-t0:.1f}s vars {rows.nvar} rows {len(rows.fam)} {info}", flush=True)
        if mode == "pinrate":
            tally["built"] += 1
            continue
        if mode == "gf2":
            t1 = time.time()
            verdict, rank, cert = gf2_eliminate(rows)
            print(f"  GF(2) {verdict} rank {rank} {time.time()-t1:.1f}s", flush=True)
            tally[verdict] += 1
            if cert:
                report_cert(rows, cert)
        elif mode == "lc":
            opts, base, _ = data[0]
            v0, r0, _ = gf2_eliminate(rows)
            rows.drop(lambda f: f.endswith(".cap"))
            Aq, bq = to_csr(rows)
            Ad = Aq.toarray().astype(float)
            rk = np.linalg.matrix_rank(Ad)
            rkb = np.linalg.matrix_rank(np.hstack([Ad, bq[:, None]]))
            nlc = add_letter_class_rows(rows, stars, K, opts, base)
            v1, r1, _ = gf2_eliminate(rows)
            Aq2, bq2 = to_csr(rows)
            Ad2 = Aq2.toarray().astype(float)
            rk2 = np.linalg.matrix_rank(Ad2)
            rkb2 = np.linalg.matrix_rank(np.hstack([Ad2, bq2[:, None]]))
            print(f"  GF(2) with cap: {v0} rank {r0}; without cap + {nlc} LC rows: {v1} rank {r1}",
                  flush=True)
            print(f"  Q rank (no cap): A {rk}, [A|b] {rkb}; with LC: A {rk2}, [A|b] {rkb2}", flush=True)
            tally[f"LC adds Q-rank {rk2 - rk}"] += 1
        elif mode == "farkas":
            rows.drop(lambda f: f.endswith(".cap"))
            res = solve_milp(rows, tlim, integral=False)
            tally[f"lp status {res.status}"] += 1
            if res.status == 2:
                farkas(rows, tlim)
        elif mode == "lpmilp":
            # integer search only on draws whose LP relaxation is feasible
            rows.drop(lambda f: f.endswith(".cap"))
            res = solve_milp(rows, tlim, integral=False)
            if res.status != 0:
                tally[f"lp status {res.status}"] += 1
                continue
            res = solve_milp(rows, tlim, integral=True)
            tally[f"lp ok, milp status {res.status}"] += 1
        elif mode in ("lp", "milp"):
            rows.drop(lambda f: f.endswith(".cap"))
            res = solve_milp(rows, tlim, integral=(mode == "milp"))
            tally[f"status {res.status}"] += 1
        elif mode == "aw":
            assert anchors == [0]
            rows.drop(lambda f: f.endswith(".cap"))
            res = solve_milp(rows, tlim, integral=True)
            if res.x is None:
                tally[f"one-point status {res.status}"] += 1
                continue
            opts = data[0][0]
            verdict = aw_completion(stars, opts, res.x, tlim, lm_rounds=3)
            print(f"  {verdict}", flush=True)
            tally[verdict] += 1
        else:
            raise SystemExit(f"unknown mode {mode}")
    print(f"tally {dict(tally)}", flush=True)


if __name__ == "__main__":
    main()
