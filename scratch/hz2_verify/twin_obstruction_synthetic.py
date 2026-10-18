"""Track F: synthetic test of steps 3-4 of scratch/twin_obstruction_candidate.md (EXPLORED).

Build every structure the note derives in step 2 for m = 7: Q = H + 2P on 42 = 21 x 2 vertices,
H a 2-lift of KG(7,2) with edge signs sigma.  Check which conditions hold:
  - row sum 12, row-square sum 14, (Ue): must hold for every sigma (they were used up in 1-2);
  - (U) at disjoint base pairs: must hold iff every KG(7,2) triangle is balanced (step 3);
  - (U) at intersecting base pairs: must fail for every sigma (step 4).
Signs tested: 200 random sigma, 200 random coboundaries (balanced), and sigma = 0.
Run: python3 -I scratch/hz2_verify/twin_obstruction_synthetic.py
"""
import itertools
import random

import numpy as np

pairs = list(itertools.combinations(range(7), 2))
V = [(p, s) for p in pairs for s in (0, 1)]
ix = {v: i for i, v in enumerate(V)}
disj = [(a, b) for a in pairs for b in pairs if not set(a) & set(b)]
tri = [(a, b, c) for a, b, c in itertools.combinations(pairs, 3)
       if not (set(a) & set(b) or set(a) & set(c) or set(b) & set(c))]
I, J = np.eye(42, dtype=int), np.ones((42, 42), dtype=int)
M = np.array([[len(set(u[0]) & set(v[0])) for v in V] for u in V])
E = np.array([[int(i in u[0]) for u in V] for i in range(7)])  # E[v, w]
P = np.zeros((42, 42), dtype=int)
for (p, s) in V:
    P[ix[(p, s)], ix[(p, 1 - s)]] = 1


def build(sig):
    H = np.zeros((42, 42), dtype=int)
    for a, b in disj:
        sg = sig[frozenset((a, b))]
        for s in (0, 1):
            H[ix[(a, s)], ix[(b, s ^ sg)]] = 1
    return H + 2 * P


def check(sig):
    Q = build(sig)
    L = Q @ Q + Q + M
    R = 12 * I + 4 * J
    ok_rows = (Q.sum(1) == 12).all() and ((Q * Q).sum(1) == 14).all() and (Q == Q.T).all()
    ok_ue = ((E @ Q.T) + 2 * E == 4).all()  # (E Q^T)[v, o] = sum_w E[v,w] Q[o,w]
    ok_disj = all(L[ix[(a, s)], ix[(b, t)]] == R[0, 1] for a, b in disj for s in (0, 1) for t in (0, 1))
    inter = [(u, v) for u in V for v in V if len(set(u[0]) & set(v[0])) == 1]
    ok_inter = all(L[ix[u], ix[v]] == 4 for u, v in inter)
    balanced = all((sig[frozenset((a, b))] + sig[frozenset((b, c))] + sig[frozenset((a, c))]) % 2 == 0
                   for a, b, c in tri)
    h2 = {int((Q - 2 * P)[ix[u]] @ (Q - 2 * P)[:, ix[v]]) for u, v in inter}
    return ok_rows, ok_ue, ok_disj, balanced, ok_inter, h2


rng = random.Random(7)
edges = [frozenset((a, b)) for a, b in disj]
edges = list(dict.fromkeys(edges))
assert len(edges) == 105 and len(tri) == 105
stats = {"random": [], "coboundary": [], "zero": []}
for _ in range(200):
    stats["random"].append(check({e: rng.randrange(2) for e in edges}))
for _ in range(200):
    f = {p: rng.randrange(2) for p in pairs}
    stats["coboundary"].append(check({e: (f[min(e)] + f[max(e)]) % 2 for e in edges}))
stats["zero"].append(check({e: 0 for e in edges}))
bad = 0
for kind, rows in stats.items():
    rs = all(r[0] for r in rows); ue = all(r[1] for r in rows)
    iff = all(r[2] == r[3] for r in rows)
    nbal = sum(r[3] for r in rows)
    inter_fail = all(not r[4] for r in rows)
    h2 = sorted(set().union(*(r[5] for r in rows)))
    print(f"{kind}: n={len(rows)} rowsum/rowsq/symmetric {rs}; (Ue) {ue}; "
          f"(U) on disjoint pairs <=> balanced {iff} (balanced: {nbal}); "
          f"(U) fails at some intersecting pair {inter_fail}; (H^2)(x,y) values there {h2}")
    bad += (not rs) + (not ue) + (not iff) + (not inter_fail) + (3 in h2 and kind != "random")
print("consistent with steps 3-4" if not bad else "INCONSISTENT")
raise SystemExit(1 if bad else 0)
