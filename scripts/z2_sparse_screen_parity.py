"""Screen of the twin-edge parity argument (11_sparse_cubes.md, Theorem P) on every control with a
twin edge.  EXPLORED.

Twin edge i0, p = 2 i0, W = far vertices not meeting E_i0, Phi(v) = {z : {p,z} ~ v}.  For a triangle
T of edges other than i0:
  k(v)  = |base Phi(v) cap T|,  mp(v) = #{s in T : v contains the even point 2s},
  E3    = orbits {v, tv} over a base inside T whose vertices have both T-points even or both odd,
  f(o)  = [o not in E3] + sum_{v in o} ([k(v) = 2] + k(v) mp(v)),
  S     = sum_o f(o).
Claims checked:
  P1 (C1, k-general)  #{v : Phi(v) inside the points of T} = 12
  P2 (M1, k-general)  sum_v k(v) mp(v) = 24
  P3                  #{orbits} - 3 = |W|/2 - 3
  P4 (k = 14 only)    f(o) even for every orbit -- at k = 22 it must fail somewhere, since S is odd.
  P5                  f(o) is even for every orbit o with e_T(v) + k(v) + k(tv) = 3 (the 1-factor
                      identity restricted to T), i.e. the case analysis itself is k-general.
"""
import collections
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import z2_sparse_ctl as ctl  # noqa: E402

C = ctl.load()
tally = collections.Counter()
for c in C:
    ctl.enrich(c)
    m, NE, X, flip, mu, nu = c["m"], c["NE"], c["X"], c["flip"], c["mu"], c["nu"]
    k = 2 * m
    if m < 4:
        continue
    idx = {pq: i for i, pq in enumerate(NE)}
    F = lambda a, b: idx[(min(a, b), max(a, b))]
    twin = [i for i in range(m) if all(mu[q][u] == u ^ 1 and nu[q][u] == u ^ 1
                                       for q in (2 * i, 2 * i + 1) for u in mu[q])]
    for i0 in twin[:1]:
        p = 2 * i0
        Npts = [z for z in range(k) if z // 2 != i0]
        W = [y for y, (a, b) in enumerate(NE) if a // 2 != i0 and b // 2 != i0]
        Phi = {y: frozenset(z for z in Npts if X[y][F(p, z)]) for y in W}
        others = [s for s in range(m) if s != i0]
        for T in itertools.combinations(others, 3):
            Tset = set(T)
            Tpts = {2 * s for s in T} | {2 * s + 1 for s in T}
            kk = {v: len({z // 2 for z in Phi[v]} & Tset) for v in W}
            mp = {v: sum(1 for z in NE[v] if z // 2 in Tset and z % 2 == 0) for v in W}
            eT = {v: sum(1 for z in NE[v] if z // 2 in Tset) for v in W}
            P1 = sum(1 for v in W if Phi[v] <= Tpts)
            P2 = sum(kk[v] * mp[v] for v in W)
            orbs = {frozenset((v, flip[v])) for v in W}
            S, odd, odd_ok, n_ok = 0, 0, 0, 0
            for o in orbs:
                v, tv = sorted(o)
                inside = eT[v] == 2
                e3 = inside and mp[v] in (0, 2)
                f = (0 if e3 else 1) + sum(int(kk[u] == 2) + kk[u] * mp[u] for u in (v, tv))
                S += f
                factor = eT[v] + kk[v] + kk[tv] == 3
                n_ok += factor
                if f % 2:
                    odd += 1
                    odd_ok += factor
            tally[(c["graph"], "P1", P1 == 12, "P2", P2 == 24, "S odd", S % 2 == 1,
                   "orbits with odd f", odd > 0, "odd f among 1-factor-type orbits (P5 fails)", odd_ok)] += 1
for kk_, v in sorted(tally.items(), key=str):
    print(kk_, v)
