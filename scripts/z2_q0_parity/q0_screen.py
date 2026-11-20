"""Control screens for the q0 vertex-level row families (docs/hz2_paths/13_q0_parity.md).

Checks every row family and intermediate claim on all 363 control involutions
(Paley(9) 9, BvLS 243, Gamma' 3, Gamma3 27, Gamma4 81).  The controls are actual
srg(4m^2, 2m, 1, 2) graphs (k = 2m), so every k-general identity must hold on all
of them, and every claim that uses k = 14 must fail somewhere at k = 22 (or use 14
visibly).  No control has K empty: each has at least one quotient-twin edge.

Status: EXPLORED.  Run:  python3 -I q0_screen.py Q0_CTL.pkl
"""
import itertools
import pickle
import sys
from collections import Counter

import numpy as np

CTL = pickle.load(open(sys.argv[1], "rb"))
FAILS = Counter()
HOLDS = Counter()
NOTES = []


def check(fam, ok, where=""):
    if ok:
        HOLDS[fam] += 1
    else:
        FAILS[fam] += 1
        if FAILS[fam] <= 3:
            NOTES.append(f"FAIL {fam} {where}")


def analyze(c):
    name, m = c["graph"], c["m"]
    NE, idx, X = c["NE"], c["idx"], c["X"]
    mu, nu, phi, psi = c["mu"], c["nu"], c["phi"], c["psi"]
    k2 = 2 * m
    twin = lambda z: z ^ 1
    if m < 4:
        for p in range(k2):
            check("R1-incidence", all(len(phi[p][v]) == 2 for v in phi[p]), f"{name} p={p}")
        return None
    flipl = np.array([idx[(min(x ^ 1, y ^ 1), max(x ^ 1, y ^ 1))] for x, y in NE])
    AV = np.zeros((len(NE), k2), dtype=np.int8)
    for v, (x, y) in enumerate(NE):
        AV[v, x] = 1
        AV[v, y] = 1
    for p in range(k2):
        pt = p ^ 1
        W = np.array([v for v, (x, y) in enumerate(NE) if p not in (x, y) and pt not in (x, y)])
        Y = [z for z in range(k2) if z // 2 != p // 2]
        mu_p, nu_p = mu[p], nu[p]
        PHI = np.zeros((len(NE), k2), dtype=np.int8)
        for v in W:
            for z in phi[p][v]:
                PHI[v, z] = 1
        # R1
        ok1 = all(len(phi[p][v]) == 2 and len(psi[p][v]) == 2 for v in W)
        check("R1-incidence", ok1, f"{name} p={p}")
        # R2
        nonmu = {frozenset((a, b)) for a, b in itertools.combinations(Y, 2) if mu_p[a] != b}
        img = [phi[p][v] for v in W]
        check("R2-bij-inj", len(set(img)) == len(img), f"{name} p={p}")
        check("R2-bij-nonmu", all(s in nonmu for s in img), f"{name} p={p}")
        check("R2-bij-onto", set(img) == nonmu, f"{name} p={p}")
        # R3
        ok3 = all(psi[p][v] == frozenset(twin(z) for z in phi[p][flipl[v]]) for v in W)
        check("R3-psi-flip", ok3, f"{name} p={p}")
        # R4: #{v : a in v, x in Phi(v)} = 2 - [mu_p(x)=a] - [nu_p(x)=a']  (a, x diff edges)
        M = (AV[W].T @ PHI[W]).astype(int)  # M[a, x] = count
        for a in Y:
            for x in Y:
                if a // 2 == x // 2:
                    continue
                rhs = 2 - int(mu_p[x] == a) - int(nu_p[x] == twin(a))
                check("R4-step3", M[a, x] == rhs, f"{name} p={p} a={a} x={x} {M[a, x]}!={rhs}")
        # R5, R6
        diag = AV[W].T @ PHI[W]
        for a in Y:
            check("R5-overlap", diag[a, a] == int(mu[a][p] // 2 != p // 2 and mu[a][p] // 2 != a // 2),
                  f"{name} p={p} a={a}")
            check("R6-twin-side",
                  diag[a, twin(a)] == 1 - int(mu_p[a] == twin(a)), f"{name} p={p} a={a}")
        # ---- R9 at p = 0: Theorem P total with q0 defect terms, triangle T = {1,2,3}
        if p != 0:
            continue
        T = [1, 2, 3]
        PT = [z for s in T for z in (2 * s, 2 * s + 1)]
        E3 = set()
        for i, j in itertools.combinations(T, 2):
            for (x, y) in [(2 * i, 2 * j), (2 * i + 1, 2 * j + 1)]:
                E3.add(frozenset((int(flipl[idx[(x, y)]]), idx[(x, y)])))
        E3 = {frozenset(o) for o in E3}
        seen = set()
        orbs = []
        for v in W:
            o = frozenset((int(v), int(flipl[v])))
            if tuple(sorted(o)) not in seen:
                seen.add(tuple(sorted(o)))
                orbs.append(o)

        def kk(v):
            return len({z // 2 for z in phi[p][v]} & set(T))

        def mm(v):
            return sum(1 for s in T if 2 * s in NE[v])

        def tau(v):
            s = phi[p][v]
            return int(any(s == frozenset((2 * j, 2 * j + 1)) for j in T))

        lhs_S = (sum(1 for o in orbs if o not in E3)
                 + sum(1 for v in W if kk(v) == 2)
                 + sum(kk(int(v)) * mm(int(v)) for v in W))
        c_T = sum(1 for a, b in itertools.combinations(PT, 2)
                  if a // 2 != b // 2 and mu_p[a] == b)
        rhs1 = (len(orbs) - 3) + (12 - c_T) + sum(
            sum(1 for z in phi[p][v] if z in PT) * mm(int(v)) for v in W) \
            - sum(tau(int(v)) * mm(int(v)) for v in W)
        Csum = 0
        for s in T:
            a = 2 * s
            for z in PT:
                if z // 2 == s:
                    if z == a:
                        Csum += int(mu[a][p] // 2 != p // 2 and mu[a][p] // 2 != a // 2)
                    else:
                        Csum += 1 - int(mu_p[a] == twin(a))
                else:
                    Csum += 2 - int(mu_p[z] == a) - int(nu_p[z] == twin(a))
        rhs2 = (len(orbs) - 3) + (12 - c_T) + Csum - sum(tau(int(v)) * mm(int(v)) for v in W)
        sum_delta = sum(int(mu[2 * s][p] // 2 != p // 2 and mu[2 * s][p] // 2 != s) for s in T)
        sum_presnu = sum(int(nu_p[2 * s] == 2 * s + 1) for s in T)
        sum_mu_in = sum(int(mu_p[2 * s] in PT) for s in T)
        sum_nu_in = sum(int(nu_p[2 * s + 1] in PT) for s in T)
        rhs3 = (len(orbs) - 3) + 12 - c_T + sum_delta + 27 + sum_presnu \
            - sum_mu_in - sum_nu_in - sum(tau(int(v)) * mm(int(v)) for v in W)
        check("R9-count", lhs_S == rhs1, f"{name} {lhs_S}!={rhs1}")
        check("R9-count", lhs_S == rhs2, f"{name} {lhs_S}!={rhs2}")
        check("R9-count", lhs_S == rhs3, f"{name} {lhs_S}!={rhs3}")
        if name == "Gamma3" and c["a"] == 0:
            NOTES.append(f"sample {name} a=0 p=0: S={lhs_S} rhs3={rhs3} c_T={c_T} "
                         f"delta={sum_delta} presnu={sum_presnu} muin={sum_mu_in} "
                         f"nuin={sum_nu_in} taum={sum(tau(int(v)) * mm(int(v)) for v in W)}")
    # ---- k-dependent claims (must fail at k = 22)
    p, pt = 0, 1
    W = [v for v, (x, y) in enumerate(NE) if p not in (x, y) and pt not in (x, y)]
    degs = sorted({int(X[v][W].sum()) for v in W})
    check("K14-degW-8", all(d == 8 for d in degs), f"{name} degs={degs}")
    for z in range(2 * m):
        if z // 2 == 0:
            continue
        d = sum(1 for v in W if z in phi[p][v])
        check("K14-stardeg-10", d == 10, f"{name} z={z} d={d}")
    return dict(name=name, m=m, K=c["K"], twin_edges=c["twin_edges"], degs=degs)


kinds = Counter()
deg_sample = {}
for c in CTL:
    info = analyze(c)
    if info:
        kinds[(info["name"], len(info["K"]), len(info["twin_edges"]))] += 1
        deg_sample.setdefault(info["name"], info["degs"])

print(f"controls: {len(CTL)}")
print("HOLDS:")
for k_ in sorted(HOLDS):
    print(f"  {k_}: {HOLDS[k_]}")
print("FAILS:")
for k_ in sorted(FAILS):
    print(f"  {k_}: {FAILS[k_]}")
print("deg(W) sample per graph:", deg_sample)
print("census (name, |K|, #twin edges) -> count:")
for k_, v in sorted(kinds.items()):
    print(f"  {k_}: {v}")
print("notes:")
for n in NOTES[:20]:
    print(" ", n)
