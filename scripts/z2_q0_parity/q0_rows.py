"""Shared row builder for the q0 vertex-level system (m matching edges, k = 2m).

Variables (indices):
  x(v, S)     Phi_p(v) = S, p = 0 the even point of edge 0;  v in W (2-subsets of the
              12 points of Y with points in different edges);  S any 2-subset of Y
  m_q(a, b)   [mu_q(a) = b] for {a,b} outside E_q, all 2m points q
  n_q(a, b)   [nu~_q(a) = b]
Rows are the integer identities screened on the 363 controls by q0_screen.py and
audited as an encoding by q0_audit.py:
  EX1, EX2, M, X (cross identity), ST3 (corrected Step 3), R5 (overlap), R6
  (twin-side), L (star link  [x in Phi(v)] = [mu_x(p) = y]  for v = {x,y}).
Bit equalities (X, L) are written with signed coefficients over Z and reduce to the
XOR form used by q0_gf2.py modulo 2.
K rows (exact kind-2 graph on the matching edges): kind-2 pair {i,j} forces both
b0 bits m(2i, 2j, 2j+1) = m(2j, 2i, 2i+1) = 1; a non-kind-2 pair gets the
inequality m(2i, 2j, 2j+1) + m(2j, 2i, 2i+1) <= 1 (exact, verified on controls).
Status: EXPLORED.
"""
import itertools


def layout(m):
    k2 = 2 * m
    Y = list(range(2, k2))
    psets = [frozenset(p) for p in itertools.combinations(Y, 2)]
    W = [frozenset(p) for p in itertools.combinations(Y, 2) if p[0] // 2 != p[1] // 2]
    widx = {v: i for i, v in enumerate(W)}
    names = []
    xv = {}
    for v in range(len(W)):
        for s in range(len(psets)):
            xv[(v, s)] = len(names)
            names.append(("x", v, s))
    mv, nv = {}, {}
    for q in range(k2):
        pts = [z for z in range(k2) if z // 2 != q // 2]
        for a, b in itertools.combinations(pts, 2):
            mv[(q, a, b)] = len(names)
            names.append(("m", q, a, b))
            nv[(q, a, b)] = len(names)
            names.append(("n", q, a, b))
    return dict(m=m, k2=k2, Y=Y, psets=psets, W=W, widx=widx, xv=xv, mv=mv, nv=nv,
                names=names, nv_tot=len(names))


def mget(L, q, a, b):
    return L["mv"][(q, min(a, b), max(a, b))]


def nget(L, q, a, b):
    return L["nv"][(q, min(a, b), max(a, b))]


def build_rows(L, K_edges=None, include_x=True):
    """Return rows as (fam, dict coef, lb, ub).  K_edges: set of kind-2 pairs, or None
    to omit the K rows entirely."""
    m, k2 = L["m"], L["k2"]
    Y, psets, W, widx, xv = L["Y"], L["psets"], L["W"], L["widx"], L["xv"]
    rows = []

    def add(fam, terms, lb, ub):
        """terms: list of (index, coef)."""
        cnt = {}
        for i, v in terms:
            cnt[i] = cnt.get(i, 0) + v
        rows.append((fam, {i: v for i, v in cnt.items() if v}, lb, ub))

    if include_x:
        for v in range(len(W)):
            add("EX1", [(xv[(v, s)], 1) for s in range(len(psets))], 1, 1)
        for s, S in enumerate(psets):
            a, b = tuple(S)
            add("EX2", [(xv[(v, s)], 1) for v in range(len(W))]
                + [(mget(L, 0, a, b), 1)], 1, 1)
    for q in range(k2):
        pts = [z for z in range(k2) if z // 2 != q // 2]
        for a in pts:
            add("M", [(mget(L, q, a, b), 1) for b in pts if b != a], 1, 1)
            add("M", [(nget(L, q, a, b), 1) for b in pts if b != a], 1, 1)
    for q in range(k2):
        for u in range(k2):
            if u // 2 != q // 2:
                add("X", [(nget(L, q, u, u ^ 1), 1), (mget(L, u, q, q ^ 1), -1)], 0, 0)
    if include_x:
        for a in Y:
            for x in Y:
                if a // 2 == x // 2:
                    continue
                d = [(xv[(widx[v], s)], 1) for v in W if a in v
                     for s in range(len(psets)) if x in psets[s]]
                d += [(mget(L, 0, x, a), 1), (nget(L, 0, x, a ^ 1), 1)]
                add("ST3", d, 2, 2)
        for a in Y:
            d = [(xv[(widx[v], s)], 1) for v in W if a in v
                 for s in range(len(psets)) if (a ^ 1) in psets[s]]
            d += [(mget(L, 0, a, a ^ 1), 1)]
            add("R6", d, 1, 1)
        for a in Y:
            d = [(xv[(widx[v], s)], 1) for v in W if a in v
                 for s in range(len(psets)) if a in psets[s]]
            d += [(mget(L, a, 0, 1), 1)]
            add("R5", d, 1, 1)
        for v in W:
            x, y = tuple(sorted(v))
            add("L", [(xv[(widx[v], s)], 1) for s in range(len(psets)) if x in psets[s]]
                + [(mget(L, x, 0, y), -1)], 0, 0)
            add("L", [(xv[(widx[v], s)], 1) for s in range(len(psets)) if y in psets[s]]
                + [(mget(L, y, 0, x), -1)], 0, 0)
    if K_edges is not None:
        for i, j in itertools.combinations(range(m), 2):
            u1 = mget(L, 2 * i, 2 * j, 2 * j + 1)
            u2 = mget(L, 2 * j, 2 * i, 2 * i + 1)
            if (min(i, j), max(i, j)) in K_edges:
                add("K+", [(u1, 1)], 1, 1)
                add("K+", [(u2, 1)], 1, 1)
            else:
                add("K-", [(u1, 1), (u2, 1)], 0, 1)
    return rows
