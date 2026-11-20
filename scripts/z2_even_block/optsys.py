"""One-point option systems of note 22, for any m (k = 2m).  EXPLORED tool (prompt 31b).

The rows are those of scripts/z2_q0_global/global_anchor.py (note 22), rewritten for 2m points
so that the same code runs at m = 7 and on the m = 11 controls.  global_anchor.py is unchanged.

Points 0..2m-1, edge i = {2i, 2i+1}, x' = x ^ 1.  Anchor edge e, anchor point u = 2e.  The star at
u is (mu, nu): fixed-point-free involutions on the 2m - 2 points off E_e, with
{u,x} ~ {u,y} iff mu(x) = y and {u,x} ~ {u',y} iff nu(x) = y'.  W = far vertices avoiding E_e,
orbit representatives (x, y), x < y, x even.  The option of an orbit {v, tv} is
(A, B) = (Phi_u(v), Phi_u(tv)), Phi_u(w) = {z : {u,z} ~ w}; A, B are 2-subsets of the points off
E_e that are not mu-pairs.

Rows (exact over Z, k-general unless marked):
  orbit    one option per orbit
  A(S)     each non-mu pair S is Phi_u of exactly one w in W              (Step A)
  B(a,x)   #{w : a in w, x in Phi_u(w)} = 2 - [mu x = a] - [nu x = a']    (Step B)
  Bov(a)   #{w : a in w, a in Phi_u(w)} = 1 - [nu a = a']
  Btw(a)   #{w : a in w, a' in Phi_u(w)} = 1 - [mu a = a']
  C4(x,w)  #{w in W : x in Phi_u, w in Phi_u'} = common W-neighbours of {u,x}, {u',w}
  G1       (option filter) for a kind-2 edge s at e: orbits meeting E_s see no cell, the others
           at most one: n_letter(A, B, s) = |A & E_s| + |B & E_s| in {0, 1}
  G3       for a kind-2 edge s: #{orbits avoiding E_s with n_letter = 1}
           = N_s - (k - 4)(k - 14)/4  (note 22 section 1; at k = 14 every such orbit sees one cell)
  links    between two anchors e1, e2: the four bits {u1,u2} ~ v, {u1,u2} ~ tv, {u1,u2'} ~ v,
           {u1',u2} ~ v, read at both anchors (note 22 section 4)
The capacity parity rows of global_anchor.py are not used (no integer lift was derived for them).
Pins are optional: they need the stars at the points of v, which a local search does not fix.
"""
import itertools
from collections import Counter

TW = lambda z: z ^ 1


def even_mask(m):
    return sum(1 << (2 * i) for i in range(m))


def tw_mask(mask, m):
    ev = even_mask(m)
    return ((mask & ev) << 1) | ((mask >> 1) & ev)


def bits(mask):
    out = []
    while mask:
        b = mask & -mask
        out.append(b.bit_length() - 1)
        mask ^= b
    return out


def meets(vmask, edge):
    return (vmask >> (2 * edge)) & 3


def n_letter(A, B, s):
    e = 2 * s
    return ((A >> e) & 1) + ((A >> (e + 1)) & 1) + ((B >> e) & 1) + ((B >> (e + 1)) & 1)


def far_orbits(m, avoid):
    pts = [z for z in range(2 * m) if z // 2 not in avoid]
    return [(a, b) for a, b in itertools.combinations(pts, 2) if a // 2 != b // 2 and a % 2 == 0]


def pin(stars, u, x, y, z):
    """[z in Phi_u({x, y})] for z on the edges of x and y (note 22 section 2.1)."""
    if z == x:
        return stars[x][0][u] == y
    if z == TW(x):
        return stars[x][1][y] == TW(u)
    if z == y:
        return stars[y][0][u] == x
    if z == TW(y):
        return stars[y][1][x] == TW(u)
    raise ValueError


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


class Anchor:
    """Options of one anchor edge e with star (mu, nu) at u = 2e."""

    def __init__(self, m, e, mu, nu, sat, exact_g3, stars=None, keep=None):
        self.m, self.e, self.u = m, e, 2 * e
        self.mu, self.nu, self.sat = mu, nu, tuple(sat)
        u = self.u
        self.points = [z for z in range(2 * m) if z // 2 != e]
        self.good = [(1 << a) | (1 << b) for a, b in itertools.combinations(self.points, 2)
                     if mu[a] != b]
        self.orbs = far_orbits(m, {e})
        self.opts = []
        self.empty = 0
        for oi, (x, y) in enumerate(self.orbs):
            v = (1 << x) | (1 << y)
            tv = tw_mask(v, m)
            if stars is not None:
                tx, ty = TW(x), TW(y)
                own = (x, tx, y, ty)
                ownm = sum(1 << z for z in own)
                wa = sum(1 << z for z in own if pin(stars, u, x, y, z))
                wb = sum(1 << z for z in own if pin(stars, u, tx, ty, z))
                As = [A for A in self.good if A & ownm == wa]
                Bs = [B for B in self.good if B & ownm == wb]
            else:
                As = Bs = self.good
            n0 = len(self.opts)
            for A in As:
                for B in Bs:
                    ok = True
                    for s in self.sat:
                        n = n_letter(A, B, s)
                        if meets(v, s):
                            if n:
                                ok = False
                                break
                        elif n > 1 or (exact_g3 and n != 1):
                            ok = False
                            break
                    if ok and (keep is None or keep(oi, A, B)):
                        self.opts.append((oi, v, tv, A, B))
            if len(self.opts) == n0:
                self.empty += 1


def fill_anchor(rows, an, base, tag, k):
    m, mu, nu, points, good, orbs = an.m, an.mu, an.nu, an.points, an.good, an.orbs
    orbit_row = [rows.add(f"{tag}.orbit", 1, note=f"{tag}.orbit {orbs[i]}") for i in range(len(orbs))]
    a_row = {S: rows.add(f"{tag}.A", 1, note=f"{tag}.A {bits(S)}") for S in good}
    b_row = {}
    for a in points:
        for x in points:
            if a // 2 != x // 2:
                rhs = 2 - int(mu[x] == a) - int(nu[x] == TW(a))
                b_row[(a, x)] = rows.add(f"{tag}.B", rhs, note=f"{tag}.B a={a} x={x} rhs={rhs}")
    bov = {a: rows.add(f"{tag}.Bov", 1 - int(nu[a] == TW(a)), note=f"{tag}.Bov a={a}") for a in points}
    btw = {a: rows.add(f"{tag}.Btw", 1 - int(mu[a] == TW(a)), note=f"{tag}.Btw a={a}") for a in points}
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
            c4[(x, w)] = rows.add(f"{tag}.C4", rhs, note=f"{tag}.C4 x={x} w={w} rhs={rhs}")
    g3 = {}
    for s in an.sat:
        n_s = sum(1 for (x, y) in orbs if x // 2 != s and y // 2 != s)
        g3[s] = rows.add(f"{tag}.G3", n_s - (k - 4) * (k - 14) // 4, note=f"{tag}.G3 s={s}")
    for j, (oi, v, tv, A, B) in enumerate(an.opts):
        col = base + j
        rows.acc(orbit_row[oi], col, 1)
        rows.acc(a_row[A], col, 1)
        rows.acc(a_row[B], col, 1)
        tA, tB = tw_mask(A, m), tw_mask(B, m)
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
        for s in an.sat:
            if not meets(v, s) and n_letter(A, B, s) == 1:
                rows.acc(g3[s], col, 1)


def add_links(rows, an1, base1, an2, base2):
    u1, u2 = an1.u, an2.u
    idx2, idx1 = {}, {}
    for j, o in enumerate(an2.opts):
        idx2.setdefault(o[1], []).append(j)
    for j, o in enumerate(an1.opts):
        idx1.setdefault(o[1], []).append(j)
    specs = [((u2, 3), (u1, 3)), ((u2, 4), (u1, 4)), ((u2 + 1, 3), (u1 + 1, 4)), ((u2 + 1, 4), (u1 + 1, 3))]
    n = 0
    for vmask, js1 in idx1.items():
        if meets(vmask, an1.e) or meets(vmask, an2.e):
            continue
        js2 = idx2.get(vmask, [])
        for (p1, f1), (p2, f2) in specs:
            r = rows.add(f"x{an1.e}{an2.e}", 0, note=f"x{an1.e}{an2.e} v={bits(vmask)} {p1},{p2}")
            for j in js1:
                if (an1.opts[j][f1] >> p1) & 1:
                    rows.acc(r, base1 + j, 1)
            for j in js2:
                if (an2.opts[j][f2] >> p2) & 1:
                    rows.acc(r, base2 + j, -1)
            n += 1
    return n


def build(m, k, anchors, links=True):
    """anchors: list of Anchor.  Returns rows and the column base of each anchor."""
    rows = Rows()
    bases = []
    for an in anchors:
        b = rows.add_vars(len(an.opts))
        fill_anchor(rows, an, b, f"a{an.e}", k)
        bases.append(b)
    nl = 0
    if links:
        for i, j in itertools.combinations(range(len(anchors)), 2):
            nl += add_links(rows, anchors[i], bases[i], anchors[j], bases[j])
    return rows, bases, nl


# ---------------------------------------------------------------- solvers

def gf2_eliminate(rows):
    """Row reduction mod 2; returns verdict, rank and the certificate rows (or None)."""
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
            return "INCONSISTENT", len(piv), bits(src)
    return "consistent", len(piv), None


def cert_summary(rows, cert):
    fam = Counter(rows.fam[i].split(".")[-1] for i in cert)
    acc = Counter()
    rhs = 0
    for i in cert:
        rhs += rows.rhs[i]
        for c, v in zip(rows.cols[i], rows.vals[i]):
            acc[c] += v
    odd = sum(1 for v in acc.values() if v & 1)
    return {"rows": len(cert), "families": dict(fam), "odd_coefficients": odd, "rhs": rhs}


def to_csr(rows):
    import numpy as np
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
    A = sp.csr_matrix((dat, (ri, ci)), shape=(len(rows.fam), rows.nvar))
    return A, np.array(rows.rhs, dtype=float)


def check_point(rows, x):
    """Violated rows (index list) of the integer point x (dict col -> value or list)."""
    bad = []
    for r in range(len(rows.fam)):
        s = sum(v * x[c] for c, v in zip(rows.cols[r], rows.vals[r]))
        if s != rows.rhs[r]:
            bad.append(r)
    return bad
