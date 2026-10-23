"""GF(2) consistency of the q0 vertex-level linear system at one point.  EXPLORED.

m = 7 (k = 14): p = 0 is a point of matching edge 0, Y = the 12 points outside E_0,
W = the 60 far vertices avoiding E_0 (2-subsets of Y with points in different edges),
Omega = the 66 two-subsets of Y.

Variables:
  x(v, S)      Phi_0(v) = S                              60 x 66
  m_q(a, b)    [mu_q(a) = b], q a point, {a,b} outside E_q   14 x 66
  n_q(a, b)    [nu~_q(a) = b]                              14 x 66
  aa(v, e)     A_W-mass of v on the Y-pair e (optional)     60 x 15

Rows (every identity is k-general unless marked; each is screened on the 363
controls by q0_screen.py):
  EX1   sum_S x(v,S) = 1                              (incidence |Phi| = 2)
  EX2   sum_v x(v,S) + m_0(S) = 1                     (Phi bijection onto non-mu sets)
  M     sum_b m_q(a,b) = 1, same for n_q              (fpf involution)
  X     n_q(u,u') = m_u(q,q')                         (cross identity)
  ST3   sum_{v ni a} sum_{S ni x} x(v,S) + m_0(x,a) + n_0(x,a') = 2   (corrected Step 3)
  R6    sum_{v ni a} sum_{S ni a'} x(v,S) + m_0(a,a') = 1
  R5    sum_{v ni a} sum_{S ni a} x(v,S) + m_a(0,1) = 1
  L     sum_{S ni x} x(v,S) = m_x(0,y) for v = {x,y}  (star link)
  UeY   (System B) aggregated (Ue) mass rows, k = 14 split
  Deg   (System B) sum_e aa(v,e) = 8                  (k = 14)

Units U{...} select a case:  t1 = m_0(a,a')=1 (mu_p = t),  t2 = n_0(a,a')=1,
  z1 = m_0(a,a')=0,  z2 = n_0(a,a')=0,  K{i,j} = kind-2 pair through 0
  (m_0 bits on E_i x E_j both 1), and `m7` to add System B.

Usage: python3 -I q0_gf2.py "t1,z2"   or  "none,m7"  or  "K01,m7"
"""
import itertools
import sys

M = 7
K2 = 2 * M
Y = list(range(2, K2))          # 12 points outside E_0
twin = lambda z: z ^ 1
PSETS = [frozenset(p) for p in itertools.combinations(Y, 2)]
SIX = {s: i for i, s in enumerate(PSETS)}
W = [frozenset(p) for p in itertools.combinations(Y, 2) if p[0] // 2 != p[1] // 2]
assert len(W) == 60 and len(PSETS) == 66
WIDX = {v: i for i, v in enumerate(W)}
PAIRS = [frozenset(e) for e in itertools.combinations(range(1, M), 2)]  # 15 Y-edge pairs

# variable layout
names = []
xv = {}
for v in range(60):
    for s in range(66):
        xv[(v, s)] = len(names)
        names.append(f"x{v}_{s}")
mv = {}
nv = {}
for q in range(K2):
    pts = [z for z in range(K2) if z // 2 != q // 2]
    for a, b in itertools.combinations(pts, 2):
        mv[(q, a, b)] = len(names)
        names.append(f"m{q}_{a}_{b}")
        nv[(q, a, b)] = len(names)
        names.append(f"n{q}_{a}_{b}")
av = {}
use_aa = "m7" in sys.argv[1]
if use_aa:
    for v in range(60):
        for e in range(15):
            av[(v, e)] = len(names)
            names.append(f"a{v}_{e}")
NV = len(names)


def mget(q, a, b):
    return mv[(q, min(a, b), max(a, b))]


def nget(q, a, b):
    return nv[(q, min(a, b), max(a, b))]


def row(d, rhs):
    v = 0
    for i in d:
        v ^= 1 << i
    return (v, rhs & 1)


rows = []


def add(fam, d, rhs):
    rows.append((fam, row(d, rhs)))


# EX1
for v in range(60):
    add("EX1", [xv[(v, s)] for s in range(66)], 1)
# EX2
for s, S in enumerate(PSETS):
    a, b = tuple(S)
    add("EX2", [xv[(v, s)] for v in range(60)] + [mget(0, a, b)], 1)
# matchings
for q in range(K2):
    pts = [z for z in range(K2) if z // 2 != q // 2]
    for a in pts:
        add("M", [mget(q, a, b) for b in pts if b != a], 1)
        add("M", [nget(q, a, b) for b in pts if b != a], 1)
# cross identity n_q(u,u') = m_u(q,q')
for q in range(K2):
    for u in range(K2):
        if u // 2 == q // 2:
            continue
        add("X", [nget(q, u, u ^ 1), mget(u, q, q ^ 1)], 0)
# ST3
for a in Y:
    for x in Y:
        if a // 2 == x // 2:
            continue
        d = [xv[(WIDX[v], s)] for v in W if a in v for s in range(66) if x in PSETS[s]]
        d += [mget(0, x, a), nget(0, x, a ^ 1)]
        add("ST3", d, 0)          # 2 = 0 mod 2
# R6
for a in Y:
    d = [xv[(WIDX[v], s)] for v in W if a in v for s in range(66) if (a ^ 1) in PSETS[s]]
    d += [mget(0, a, a ^ 1)]
    add("R6", d, 1)
# R5
for a in Y:
    d = [xv[(WIDX[v], s)] for v in W if a in v for s in range(66) if a in PSETS[s]]
    d += [mget(a, 0, 1)]
    add("R5", d, 1)
# links
for v in W:
    x, y = tuple(sorted(v))
    add("L", [xv[(WIDX[v], s)] for s in range(66) if x in PSETS[s]] + [mget(x, 0, y)], 0)
    add("L", [xv[(WIDX[v], s)] for s in range(66) if y in PSETS[s]] + [mget(y, 0, x)], 0)
if use_aa:
    # UeY: for v in W, s-edge in 1..6:  sum_{t != s} aa(v,{s,t}) + N_s(v) = 4 - 2[s in base v]
    # N_s(v) = |Phi(v) cap E_s| + |Phi(tv) cap E_s|  (Psi(v) = t Phi(tv), t preserves E_s)
    flipv = {WIDX[v]: WIDX[frozenset(twin(z) for z in v)] for v in W}
    for v in W:
        vi, tv = WIDX[v], flipv[WIDX[v]]
        basev = {z // 2 for z in v}
        for s in range(1, M):
            d = []
            for e, ep in enumerate(PAIRS):
                if s in ep:
                    d.append(av[(vi, e)])
            for z in (2 * s, 2 * s + 1):
                for st in range(66):
                    if z in PSETS[st]:
                        d.append(xv[(vi, st)])
                        d.append(xv[(tv, st)])
            add("UeY", d, (4 - 2 * int(s in basev)) & 1)
        add("Deg", [av[(vi, e)] for e in range(15)], 8 & 1)

# units
spec = sys.argv[1] if len(sys.argv) > 1 else "none"
for u in spec.split(","):
    u = u.strip()
    if u in ("none", "m7"):
        continue
    if u == "t1":
        for a in Y:
            add("U-t1", [mget(0, a, a ^ 1)], 1)
    elif u == "t2":
        for a in Y:
            add("U-t2", [nget(0, a, a ^ 1)], 1)
    elif u == "z1":
        for a in Y:
            add("U-z1", [mget(0, a, a ^ 1)], 0)
    elif u == "z2":
        for a in Y:
            add("U-z2", [nget(0, a, a ^ 1)], 0)
    elif u.startswith("K") and len(u) == 3:
        # kind-2 pair {i, j} of matching edges: both b0 bits = 1
        i, j = int(u[1]), int(u[2])
        assert i != j and 0 <= i < M and 0 <= j < M
        add("U-K", [mget(2 * i, 2 * j, 2 * j + 1)], 1)
        add("U-K", [mget(2 * j, 2 * i, 2 * i + 1)], 1)
    else:
        raise SystemExit(f"unknown unit {u}")

print(f"vars {NV} rows {len(rows)} spec {spec}")

# GF(2) elimination with combination tracking
piv = {}
incon = None
comb_incon = None
order = []
for idx, (fam, (v, r)) in enumerate(rows):
    cur, crhs, comb = v, r, {idx: 1}
    while True:
        p = (cur & -cur).bit_length() - 1 if cur else None
        if p is None:
            break
        if p in piv:
            pv, prhs, pcomb = piv[p]
            cur ^= pv
            crhs ^= prhs
            for kk, vv in pcomb.items():
                comb[kk] = comb.get(kk, 0) ^ vv
                if not comb[kk]:
                    del comb[kk]
        else:
            piv[p] = (cur, crhs, comb)
            order.append(idx)
            break
    if cur == 0 and crhs == 1:
        incon = idx
        comb_incon = comb
        break
print(f"rank {len(piv)} "
      + ("INCONSISTENT" if incon is not None else "consistent"))
if comb_incon is not None:
    from collections import Counter
    c = Counter(rows[k][0] for k in comb_incon)
    print("certificate uses", len(comb_incon), "rows:", dict(c))
    print("row ids:", sorted(comb_incon))
