"""Full one-point orbit-option system at an edge with exactly two kind-2 edge-pairs.  EXPLORED.

  python3 -I q0_onepoint_deg2.py NCLASSES SEED [NSAT]

NSAT = 2 (default): the case of the note.  NSAT = 3: positive control, three kind-2 edge-pairs
{0,1}, {0,2}, {0,3}; the system must then be inconsistent (Theorem P', Conway/Z2Q0Deg3.lean).
NSAT = 0: no kind-2 edge-pair through edge 0 (the situation of K = empty at that edge).

Anchor point 0 of edge 0; the edge-pairs {0,1}, {0,2} are kind 2 (mu_0 = nu~_0 = twin on
E_1, E_2; by S1 and sB_zero_K2 every v in W has one letter at edges 1 and 2); on the eight
points of edges 3..6, mu_0 and nu~_0 are fixed-point-free involutions with no common twin pair
(no third kind-2 edge-pair at edge 0, Theorem P').  NCLASSES random cases of (mu_0, nu~_0) on
those points are drawn (seeded).

Option of an orbit o = {v, tv}: (A, B) = (Phi(v), Phi(tv)), 2-subsets of Y that are not
mu_0-pairs, with the letters at edges 1, 2.  Rows (all exact; k-general unless marked):
  orbit;  Step A for every non-mu_0 pair;  Step B for all (a, x);  B' (both forms);  C4 for all
  (u, w), including w = u' (partner of o_{0,u});  capacity (U) at the mate pair over {0, s}
  for every s (the S0 part from mu_0, nu~_0).  The saturation at edges 1, 2 (k = 14, S1) is
  imposed on the option set.  GF(2): the rows mod 2, by elimination with row tracking.
"""
import itertools
import random
import sys

NCLS = int(sys.argv[1]) if len(sys.argv) > 1 else 5
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
NSAT = int(sys.argv[3]) if len(sys.argv) > 3 else 2   # 3 = positive control (Theorem P')
rng = random.Random(SEED)
tw = lambda z: z ^ 1
Y = list(range(2, 14))
OUT = list(range(2 * (NSAT + 1), 14))   # edges NSAT+1..6
W = [frozenset(p) for p in itertools.combinations(Y, 2) if p[0] // 2 != p[1] // 2]
ORB = [v for v in W if min(v) % 2 == 0]
SAT = tuple(range(1, NSAT + 1))


def rand_fpf(points):
    pts = points[:]
    rng.shuffle(pts)
    inv = {}
    for i in range(0, len(pts), 2):
        inv[pts[i]], inv[pts[i + 1]] = pts[i + 1], pts[i]
    return inv


def draw_case():
    while True:
        mu = rand_fpf(OUT)
        nu = rand_fpf(OUT)
        if all(not (mu[2 * s] == 2 * s + 1 and nu[2 * s] == 2 * s + 1) for s in range(NSAT + 1, 7)):
            for s in SAT:
                mu[2 * s], mu[2 * s + 1] = 2 * s + 1, 2 * s
                nu[2 * s], nu[2 * s + 1] = 2 * s + 1, 2 * s
            return mu, nu


def solve(mu, nu):
    pairs = [frozenset(p) for p in itertools.combinations(Y, 2)]
    nonmu = [S for S in pairs if mu[min(S)] != max(S)]

    def ok(v, A, B):
        bv = {z // 2 for z in v}
        for s in SAT:
            n = sum(1 for z in (2 * s, 2 * s + 1) if z in A) + \
                sum(1 for z in (2 * s, 2 * s + 1) if z in B)
            if (s in bv and n) or (s not in bv and n != 1):
                return False
        return True

    VARS = [(oi, v, A, B) for oi, v in enumerate(ORB) for A in nonmu for B in nonmu if ok(v, A, B)]
    nv = len(VARS)

    def vt(v, A, B):
        tv = frozenset(map(tw, v))
        return ((v, A, frozenset(map(tw, B))), (tv, B, frozenset(map(tw, A))))  # (own, Phi, Psi)

    rows = []

    def add(fn, rhs):
        vec = 0
        for j, (oi, v, A, B) in enumerate(VARS):
            if sum(fn(*t) for t in vt(v, A, B)) & 1:
                vec |= 1 << j
        rows.append((vec, rhs & 1))

    for oi in range(len(ORB)):
        vec = 0
        for j, var in enumerate(VARS):
            if var[0] == oi:
                vec |= 1 << j
        rows.append((vec, 1))
    for S in nonmu:
        add(lambda u, P, Q, S=S: int(P == S), 1)
    for a in Y:
        for x in Y:
            if a // 2 != x // 2:
                add(lambda u, P, Q, a=a, x=x: int(a in u and x in P),
                    2 - int(mu[x] == a) - int(nu[x] == tw(a)))
        add(lambda u, P, Q, a=a: int(a in u and a in P), 1 - int(nu[a] == tw(a)))
        add(lambda u, P, Q, a=a: int(a in u and tw(a) in P), 1 - int(mu[a] == tw(a)))
    beta = lambda z: tw(nu[z])
    binv = lambda w: nu[tw(w)]
    mu1 = lambda w: tw(mu[tw(w)])
    for u in Y:
        for w in Y:
            if w // 2 == u // 2 and w != u:
                rhs = 2 - 2 * int(mu[u] == nu[u])          # w = u': partner rows
            elif w == beta(u):
                rhs = 1 - int(u == w)
            else:
                rhs = 2 - int(u == w) - int(mu[u] == binv(w)) - int(beta(u) == mu1(w))
            add(lambda uu, P, Q, u=u, w=w: int(u in P and w in Q), rhs)
    for s in range(1, 7):
        e, o = 2 * s, 2 * s + 1
        q0s = int(mu[e] == o) + int(nu[e] == o)
        s0 = sum((int(mu[u] == e) + int(nu[u] == e)) * (int(mu[u] == o) + int(nu[u] == o))
                 for u in Y)
        vec = 0
        for j, (oi, v, A, B) in enumerate(VARS):
            qe = int(e in A) + int(e in B)
            qo = int(o in A) + int(o in B)
            if (qe * qo) & 1:
                vec |= 1 << j
        rows.append((vec, (2 - q0s - s0) & 1))
    piv = {}
    for vec, rhs in rows:
        cur, cr = vec, rhs
        while cur:
            pb = cur & -cur
            if pb in piv:
                pv, pr = piv[pb]
                cur ^= pv
                cr ^= pr
            else:
                piv[pb] = (cur, cr)
                break
        if cur == 0 and cr == 1:
            return nv, len(rows), len(piv), "INCONSISTENT"
    return nv, len(rows), len(piv), "consistent"


for t in range(NCLS):
    mu, nu = draw_case()
    nv, nr, rk, verdict = solve(mu, nu)
    print(f"case {t}: mu on {OUT[0]}..13 {[mu[z] for z in OUT]}, nu {[nu[z] for z in OUT]}: "
          f"vars {nv}, rows {nr}, rank {rk}, {verdict}", flush=True)
