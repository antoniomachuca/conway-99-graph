"""Parity census of the R9 total on the controls.  EXPLORED."""
import itertools
import pickle
import sys
from collections import Counter

CTL = pickle.load(open(sys.argv[1], "rb"))
par = Counter()
for c in CTL:
    m = c["m"]
    if m < 4:
        continue
    NE, idx, mu, nu, phi = c["NE"], c["idx"], c["mu"], c["nu"], c["phi"]
    flipl = [idx[(min(x ^ 1, y ^ 1), max(x ^ 1, y ^ 1))] for x, y in NE]
    p = 0
    T = [1, 2, 3]
    PT = [z for s in T for z in (2 * s, 2 * s + 1)]
    W = [v for v, (x, y) in enumerate(NE) if p not in (x, y) and 1 not in (x, y)]
    mu_p, nu_p = mu[p], nu[p]
    E3 = set()
    for i, j in itertools.combinations(T, 2):
        for (x, y) in [(2 * i, 2 * j), (2 * i + 1, 2 * j + 1)]:
            E3.add(frozenset((flipl[idx[(x, y)]], idx[(x, y)])))
    seen, orbs = set(), []
    for v in W:
        o = frozenset((v, flipl[v]))
        if tuple(sorted(o)) not in seen:
            seen.add(tuple(sorted(o)))
            orbs.append(o)
    kk = lambda v: len({z // 2 for z in phi[p][v]} & set(T))
    mm = lambda v: sum(1 for s in T if 2 * s in NE[v])
    tau = lambda v: int(any(phi[p][v] == frozenset((2 * j, 2 * j + 1)) for j in T))
    f = {}
    for o in orbs:
        val = (0 if o in E3 else 1) + sum(kk(u) == 2 and 1 or 0 for u in o) \
            + sum(kk(u) * mm(u) for u in o)
        f[tuple(sorted(o))] = val
    lhs_S = sum(f.values())
    nodd = sum(1 for v in f.values() if v % 2)
    c_T = sum(1 for a, b in itertools.combinations(PT, 2) if a // 2 != b // 2 and mu_p[a] == b)
    sum_delta = sum(int(mu[2 * s][p] // 2 != p // 2 and mu[2 * s][p] // 2 != s) for s in T)
    sum_presnu = sum(int(nu_p[2 * s] == 2 * s + 1) for s in T)
    sum_mu_in = sum(int(mu_p[2 * s] in PT) for s in T)
    sum_nu_in = sum(int(nu_p[2 * s + 1] in PT) for s in T)
    taum = sum(tau(v) * mm(v) for v in W)
    rhs3 = (len(orbs) - 3) + 12 - c_T + sum_delta + 27 + sum_presnu \
        - sum_mu_in - sum_nu_in - taum
    assert lhs_S == rhs3
    delta = rhs3 - 63 + (63 - (len(orbs) - 3) - 36)  # offset for m; report raw defect
    defect = c_T * 0 + sum_delta + sum_presnu - sum_mu_in - sum_nu_in - taum - c_T
    par[("S odd", lhs_S % 2)] += 1
    par[("defect mod 2", defect % 2)] += 1
    par[("odd f(o) count", nodd)] += 1
    par[(c["graph"], "S odd", lhs_S % 2)] += 1
print(par)
