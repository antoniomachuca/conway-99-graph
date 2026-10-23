"""Sanity: kind-2 bit formula and an R9 defect sample from the control cache.  EXPLORED."""
import pickle
import sys

CTL = pickle.load(open(sys.argv[1], "rb"))
bad = 0
tot = 0
for c in CTL:
    m, NE, idx, mu, nu = c["m"], c["NE"], c["idx"], c["mu"], c["nu"]
    reps = [NE[r] for r in c["rep"]]
    Q, d = c["Q"], c["d"]
    base = [frozenset((x // 2, y // 2)) for x, y in reps]
    mate = [next(w for w in range(d["no"]) if w != o and base[w] == base[o]) for o in range(d["no"])]
    for o in range(d["no"]):
        (p, r) = reps[o]
        i, j = p // 2, r // 2
        b0ij = int(mu[2 * i][2 * j] == 2 * j + 1)
        b0ji = int(mu[2 * j][2 * i] == 2 * i + 1)
        b1ij = int(mu[2 * i][2 * j + 1] == 2 * j)
        b1ji = int(mu[2 * j + 1][2 * i] == 2 * i + 1)
        tot += 1
        if Q[o][mate[o]] != b0ij + b0ji:
            bad += 1
        if b0ij + b0ji != b1ij + b1ji:
            bad += 1000
        if c["K"] is not None:
            pass
print("Q(o,mate)=b0(i->j)+b0(j->i) mismatches:", bad, "of", tot, "rows")

# R9 defect sample on Gamma3 involution 0 and on BvLS involution 0
for want in (("Gamma3", None), ("BvLS", None), ("Gamma4", None), ("Gamma3", None)):
    c = next(c for c in CTL if c["graph"] == want[0])
    want = (want[0], c["a"])
    m = c["m"]
    NE, idx, mu, nu, phi = c["NE"], c["idx"], c["mu"], c["nu"], c["phi"]
    flipl = [idx[(min(x ^ 1, y ^ 1), max(x ^ 1, y ^ 1))] for x, y in NE]
    p = 0
    T = [1, 2, 3]
    PT = [z for s in T for z in (2 * s, 2 * s + 1)]
    W = [v for v, (x, y) in enumerate(NE) if p not in (x, y) and 1 not in (x, y)]
    mu_p, nu_p = mu[p], nu[p]
    import itertools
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
    lhs_S = (sum(1 for o in orbs if o not in E3) + sum(1 for v in W if kk(v) == 2)
             + sum(kk(v) * mm(v) for v in W))
    c_T = sum(1 for a, b in itertools.combinations(PT, 2) if a // 2 != b // 2 and mu_p[a] == b)
    sum_delta = sum(int(mu[2 * s][p] // 2 != p // 2 and mu[2 * s][p] // 2 != s) for s in T)
    sum_presnu = sum(int(nu_p[2 * s] == 2 * s + 1) for s in T)
    sum_mu_in = sum(int(mu_p[2 * s] in PT) for s in T)
    sum_nu_in = sum(int(nu_p[2 * s + 1] in PT) for s in T)
    taum = sum(tau(v) * mm(v) for v in W)
    rhs3 = (len(orbs) - 3) + 12 - c_T + sum_delta + 27 + sum_presnu \
        - sum_mu_in - sum_nu_in - taum
    print(f"{want[0]} a={want[1]} m={m}: S={lhs_S} rhs3={rhs3} |orbs|={len(orbs)} "
          f"c_T={c_T} delta={sum_delta} presnu={sum_presnu} muin={sum_mu_in} "
          f"nuin={sum_nu_in} taum={taum} K={c['K'][:6]}... twin={c['twin_edges']}")
