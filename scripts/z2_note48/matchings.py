"""Note 48 §3. One record per graph from the q0 control cache.

r_XY is the number of edges of tau_X that f_XY sends onto edges of tau_Y.
The reported pattern is the multiset {r_AB, r_AC, r_BC}, so it does not
depend on which vertex of the triangle is called A.

The multiset uses the direct count for every pair: r_XY is the number of
tau_X edges that f_XY sends onto tau_Y edges. A second reading of r_BC,
the size of the intersection of tau_B and tau_C after both are moved onto
X_A, is compared but not used in the multiset.
"""
import collections
import pickle
import sys

C = pickle.load(open(sys.argv[1], "rb"))
seen = {}
for c in C:
    if c["graph"] not in seen:
        seen[c["graph"]] = c


def full_graph(c):
    m, NE = c["m"], c["NE"]
    n = 1 + 2 * m + len(NE)
    adj = [set() for _ in range(n)]

    def add(u, v):
        adj[u].add(v)
        adj[v].add(u)

    for x in range(2 * m):
        add(0, 1 + x)
    for e in range(m):
        add(1 + 2 * e, 2 + 2 * e)
    for v, (x, y) in enumerate(NE):
        add(1 + 2 * m + v, 1 + x)
        add(1 + 2 * m + v, 1 + y)
    X = c["X"]
    for v in range(len(NE)):
        for w in range(v + 1, len(NE)):
            if X[v][w]:
                add(1 + 2 * m + v, 1 + 2 * m + w)
    return adj


for name, c in sorted(seen.items()):
    adj = full_graph(c)
    n = len(adj)
    degs = {len(a) for a in adj}
    lam = {len(adj[u] & adj[v]) for u in range(n) for v in adj[u]}
    mu_ = {
        len(adj[u] & adj[v])
        for u in range(n)
        for v in range(u + 1, n)
        if v not in adj[u]
    }
    rows = collections.Counter()
    viol = collections.Counter()
    for A in range(n):
        for B in adj[A]:
            if B < A:
                continue
            for Cv in adj[A] & adj[B]:
                if Cv < B:
                    continue
                D = {A, B, Cv}
                XA, XB, XC = adj[A] - D, adj[B] - D, adj[Cv] - D
                f = lambda P, T: next(iter(adj[P] & T))
                tauA = {frozenset((P, next(iter(adj[P] & XA)))) for P in XA}
                delta = rAB = rAC = 0
                for e in tauA:
                    P, P2 = tuple(e)
                    Q, Q2, R, R2 = f(P, XB), f(P2, XB), f(P, XC), f(P2, XC)
                    ab, ac = Q2 in adj[Q], R2 in adj[R]
                    rAB += ab
                    rAC += ac
                    delta += ab and ac and R in adj[Q] and R2 in adj[Q2]
                tB = {
                    frozenset((P, P2))
                    for P in XA
                    for P2 in XA
                    if P < P2 and f(P2, XB) in adj[f(P, XB)]
                }
                tC = {
                    frozenset((P, P2))
                    for P in XA
                    for P2 in XA
                    if P < P2 and f(P2, XC) in adj[f(P, XC)]
                }
                rBCi = len(tB & tC)
                tauB = {frozenset((Q, next(iter(adj[Q] & XB)))) for Q in XB}
                rBCii = sum(
                    f(tuple(e)[1], XC) in adj[f(tuple(e)[0], XC)] for e in tauB
                )
                # r_BC is the direct count: tau_B edges that f_BC sends onto tau_C.
                key = (delta, tuple(sorted((rAB, rAC, rBCii))))
                rows[key] += 1
                viol["min_i != delta"] += min(rAB, rAC, rBCi) != delta
                viol["min_ii != delta"] += min(rAB, rAC, rBCii) != delta
                viol["rBC readings differ"] += rBCi != rBCii
    print(
        f"{name}: n={n} deg={degs} lambda={lam} mu={mu_} "
        f"triangles={sum(rows.values())}"
    )
    print("  (delta, sorted {r_AB, r_AC, r_BC}): count")
    for k in sorted(rows):
        print(f"    {k}: {rows[k]}")
    print(f"  {dict(viol)}")
