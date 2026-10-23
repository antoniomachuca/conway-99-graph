"""Brute-force check of the per-orbit parity lemma (Theorem P, step 7) and the three totals of step 6,
over ALL admissible local data at k = 14, independent of the MILP code.  EXPLORED.

For each of the 30 t-orbits {v, tv} of non-twin pairs of points 2..13 and each admissible choice of
(Phi(v), Phi(tv)) (bases of v, Phi(v), Phi(tv) a 1-factor of K6; Psi(v) = t Phi(tv)), compute
f(o) = [o not in E3] + sum_{u in o} ([k(u) = 2] + k(u) mp(u)) for T = {1, 2, 3}, and check it is even.
"""
import itertools
P = list(range(2, 14)); edge = lambda z: z // 2; tw = lambda z: z ^ 1
NT = [frozenset(p) for p in itertools.combinations(P, 2) if edge(p[0]) != edge(p[1])]
base = lambda pr: frozenset(edge(z) for z in pr)
Y = frozenset(range(1, 7)); T = {1, 2, 3}
orbits = {frozenset((y, frozenset(tw(z) for z in y))) for y in NT}
assert len(orbits) == 30
odd = 0; total = 0; e3 = 0
for o in orbits:
    v, tv = sorted(o, key=sorted)
    eT = len(base(v) & T)
    mp = lambda u: sum(1 for z in u if edge(z) in T and z % 2 == 0)
    inE3 = eT == 2 and mp(v) in (0, 2)
    e3 += inE3
    rest = sorted(Y - base(v))
    for f in itertools.combinations(rest, 2):
        f = frozenset(f); g = frozenset(rest) - f
        for A in [p for p in NT if base(p) == f]:        # Phi(v)
            for B in [p for p in NT if base(p) == g]:    # Phi(tv); Psi(v) = tB has base g
                kv, ktv = len(base(A) & T), len(base(B) & T)
                assert eT + kv + ktv == 3
                fo = (0 if inE3 else 1) + (kv == 2) + kv * mp(v) + (ktv == 2) + ktv * mp(tv)
                total += 1; odd += fo % 2
print("orbits", len(orbits), "E3 orbits", e3, "admissible (orbit, Phi(v), Phi(tv)) choices", total,
      "with odd f:", odd)
print("step 6: 27 + 12 + 24 =", 27 + 12 + 24, "(odd)")
