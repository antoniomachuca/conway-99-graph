"""Screen for note 37 §4.4: the second anchor in subcase (i).  EXPLORED.

  python3 -I screen_two_anchor.py

Splits every balanced P of screen_pointing.py into two 2-factors V11 = V(p'q'), V21 = V(p'q) on the
ten points, puts V22 = tau V11, V12 = tau V21, and tests whether F = V11 + V12 (the set of the
anchor f) also meets every transversal in exactly 5 pairs.
"""
import itertools
from collections import Counter

pts = [(i, a) for i in range(5) for a in (0, 1)]
idx = {p: k for k, p in enumerate(pts)}
E = [frozenset((idx[(i, a)], idx[(j, b)])) for i, j in itertools.combinations(range(5), 2)
     for a in (0, 1) for b in (0, 1)]
tau = lambda e: frozenset(x ^ 1 for x in e)
trans = [frozenset(idx[(i, s[i])] for i in range(5)) for s in itertools.product((0, 1), repeat=5)]

def balanced(P):
    return all(sum(1 for e in P if e <= D) == 5 for D in trans)

def pointing_sets():
    pairs = list(itertools.combinations(range(5), 2))
    for bits in range(1 << 20):
        P = []
        for k, (i, j) in enumerate(pairs):
            u, v = bits >> (2 * k) & 1, bits >> (2 * k + 1) & 1
            P.append(frozenset((idx[(i, u)], idx[(j, u)])))
            P.append(frozenset((idx[(i, v)], idx[(j, 1 - v)])))
        yield P

def two_factors(P):
    P = sorted(P, key=sorted)
    out = []
    deg = [0] * 10
    rem = Counter(x for e in P for x in e)
    chosen = []
    def rec(k):
        if k == len(P):
            if all(d == 2 for d in deg):
                out.append(list(chosen))
            return
        e = P[k]
        x, y = tuple(e)
        rem[x] -= 1; rem[y] -= 1
        if deg[x] < 2 and deg[y] < 2:
            deg[x] += 1; deg[y] += 1; chosen.append(e)
            if deg[x] + rem[x] >= 2 and deg[y] + rem[y] >= 2:
                rec(k + 1)
            chosen.pop(); deg[x] -= 1; deg[y] -= 1
        if deg[x] + rem[x] >= 2 and deg[y] + rem[y] >= 2:
            rec(k + 1)
        rem[x] += 1; rem[y] += 1
    rec(0)
    return out

nP = nsplit = nok = 0
for P in pointing_sets():
    if not balanced(P):
        continue
    nP += 1
    for V11 in two_factors(P):
        nsplit += 1
        V21 = [e for e in P if e not in V11]
        F = V11 + [tau(e) for e in V21]
        if balanced(F):
            nok += 1
print("balanced P:", nP, " 2-factor splits:", nsplit, " splits with F balanced:", nok)
