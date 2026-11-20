"""Screens for the single-base saturation S1 and Theorem P' on the 363 controls.  EXPLORED.

  python3 -I q0_s1_screen.py Q0_CTL.pkl [BVLS_LIMIT]

Everything is recomputed from the residual matrix X of each control (the cached Q,
star maps and Phi are only cross-checked).  Notation of docs/hz2_paths/14_q0_*.md:
points 2j + b of N(a), twin x ^ 1, far vertex = pair of points in different edges,
orbit = {v, flip v}, Q(o, w) = number of neighbours of rep(o) in the orbit w.

S1 (kind-2 base c with orbits x, xb), screened for every kind-2 base:
  F1   Q(x, w) = Q(xb, w) = 0 for w over a base meeting c, w not over c;
  F2   Q(w, x) + Q(w, xb) <= 1 for w not over c;
  ROW  sum over orbits w over bases disjoint from c of Q(w, x) + Q(w, xb) = 2 (k - 4);
  SAT  (k = 14 step) every disjoint w has mass 1 on c.  At k = 22 the disjoint orbits
       number (m - 2)(m - 3) = 72 against the mass 36, so SAT must fail on every control.

Theorem P' at (edge i, triangle T of K-neighbours of i, anchor point p in E_i):
  A     Phi_p is a bijection from W (far vertices avoiding E_i) onto the 2-subsets of Y
        that are not mu_p-pairs;
  TW    mu_p and nu~_p are the twin map on the six points P_T;
  B     #{v in W : a in v, x in Phi(v)} = 2 for a, x in P_T in different edges;
  D     N_s(v) = 0 for s in T, s in base(v)        (sB_zero_K2);
  CAP   N_s(v) <= 1 for s in T, s not in base(v)   (F2);
  SATT  (k = 14 step) N_s(v) = 1 for s in T, s not in base(v);
  S     S = (#W-orbits - 3) + 12 + 24, computed directly from Phi;
  PAR   f(o) is even on every orbit where e_T(v) + k(v) + k(tv) = 3 (the par_data table).
"""
import collections
import itertools
import pickle
import sys

import numpy as np

CTL = pickle.load(open(sys.argv[1], "rb"))
BVLS_LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 30
TRI_CAP = 6          # triangles per edge in Theorem P' screens
TALLY = collections.Counter()
NOTE = []


def fail(tag, msg):
    TALLY[tag + " FAIL"] += 1
    if TALLY[tag + " FAIL"] <= 3:
        NOTE.append(f"{tag}: {msg}")


def ok(tag, cond, msg=""):
    if cond:
        TALLY[tag + " ok"] += 1
    else:
        fail(tag, msg)


def screen(c):
    m = c["m"]
    k = 2 * m
    NE, X, flip, rep = c["NE"], np.asarray(c["X"], dtype=np.int64), c["flip"], c["rep"]
    idx = {pq: i for i, pq in enumerate(NE)}
    no = len(rep)
    base = [frozenset((NE[r][0] // 2, NE[r][1] // 2)) for r in rep]
    Q = np.array([[X[rep[o], rep[w]] + X[rep[o], flip[rep[w]]] for w in range(no)]
                  for o in range(no)])
    assert (Q == np.array(c["Q"])).all(), "cached Q differs from X"
    mate = [next(w for w in range(no) if w != o and base[w] == base[o]) for o in range(no)]
    Kb = sorted({base[o] for o in range(no) if Q[o, mate[o]] == 2}, key=sorted)
    assert sorted(tuple(sorted(b)) for b in Kb) == sorted(tuple(e) for e in c["K"])

    # ---------------------------------------------------------------- S1
    for b in Kb:
        x, xb = [o for o in range(no) if base[o] == b]
        disj = [w for w in range(no) if not (base[w] & b)]
        meet = [w for w in range(no) if base[w] != b and base[w] & b]
        ok("S1.F1", all(Q[x, w] == 0 and Q[xb, w] == 0 for w in meet), f"{c['graph']} {sorted(b)}")
        ok("S1.F2", all(Q[w, x] + Q[w, xb] <= 1 for w in range(no) if base[w] != b),
           f"{c['graph']} {sorted(b)}")
        tot = sum(Q[w, x] + Q[w, xb] for w in disj)
        ok("S1.ROW", tot == 2 * (k - 4), f"{c['graph']} {sorted(b)} total {tot}")
        n1 = sum(1 for w in disj if Q[w, x] + Q[w, xb] == 1)
        TALLY[f"S1.SAT m={m}: {n1} of {len(disj)} disjoint orbits have mass 1"] += 1
        if m > 3:
            ok("S1.SAT fails at k=22 (as a k=14 step must)", n1 < len(disj))

    # ---------------------------------------------------------------- Theorem P'
    if m < 4:
        return
    deg = collections.Counter()
    for b in Kb:
        for e in b:
            deg[e] += 1
    for i in range(m):
        nb = sorted(j for j in range(m) if j != i and frozenset((i, j)) in Kb)
        if len(nb) < 3:
            continue
        for T in list(itertools.combinations(nb, 3))[:TRI_CAP]:
            p, pt = 2 * i, 2 * i + 1
            Y = [z for z in range(k) if z // 2 != i]
            W = [v for v, (x, y) in enumerate(NE) if x // 2 != i and y // 2 != i]
            Wset = set(W)
            PT = [z for s in T for z in (2 * s, 2 * s + 1)]

            def F(a, b):
                return idx[(min(a, b), max(a, b))]

            Phi = {v: frozenset(z for z in Y if X[F(p, z), v]) for v in W}
            Psi = {v: frozenset(z for z in Y if X[F(pt, z), v]) for v in W}
            ok("P'.card", all(len(Phi[v]) == 2 and len(Psi[v]) == 2 for v in W))
            ok("P'.Psi=tPhi(t.)", all(Psi[v] == frozenset(z ^ 1 for z in Phi[flip[v]]) for v in W))
            ok("P'.cache", all(Phi[v] == c["phi"][p][v] for v in W))
            mu, nu = c["mu"][p], c["nu"][p]
            ok("P'.TW", all(mu[z] == z ^ 1 and nu[z] == z ^ 1 for z in PT))
            # A: bijection onto non-mu pairs
            img = collections.Counter(Phi[v] for v in W)
            target = {frozenset(s) for s in itertools.combinations(Y, 2) if mu[s[0]] != s[1]}
            ok("P'.A", set(img) == target and all(n == 1 for n in img.values()))
            # B on P_T
            for a in PT:
                for x in PT:
                    if a // 2 == x // 2:
                        continue
                    n = sum(1 for v in W if a in NE[v] and x in Phi[v])
                    ok("P'.B", n == 2, f"{c['graph']} i={i} T={T} a={a} x={x} n={n}")
            satt_fail = 0
            for v in W:
                bv = {NE[v][0] // 2, NE[v][1] // 2}
                for s in T:
                    Ns = sum(1 for z in (2 * s, 2 * s + 1) if z in Phi[v]) + \
                         sum(1 for z in (2 * s, 2 * s + 1) if z in Psi[v])
                    if s in bv:
                        ok("P'.D", Ns == 0)
                    else:
                        ok("P'.CAP", Ns <= 1)
                        if Ns != 1:
                            satt_fail += 1
            TALLY[f"P'.SATT failing (v, s) pairs at m={m}"] += satt_fail
            ok("P'.SATT fails at k=22 (as a k=14 step must)", satt_fail > 0)

            def kk(v):
                return len({z // 2 for z in Phi[v]} & set(T))

            def mm(v):
                return sum(1 for s in T if 2 * s in NE[v])

            def eT(v):
                return len({NE[v][0] // 2, NE[v][1] // 2} & set(T))

            orbs = sorted({min(v, flip[v]) for v in W})
            E3 = [o for o in orbs if eT(o) == 2 and
                  (NE[o][0] % 2) == (NE[o][1] % 2)]
            ok("P'.E3", len(E3) == 3)
            S = 0
            npar_hold = npar_odd = nfail_id = 0
            for o in orbs:
                v, tv = o, flip[o]
                f = int(o not in E3) + sum(int(kk(u) == 2) + kk(u) * mm(u) for u in (v, tv))
                S += f
                if eT(v) + kk(v) + kk(tv) == 3:
                    npar_hold += 1
                    if f % 2:
                        npar_odd += 1
                else:
                    nfail_id += 1
            ok("P'.S", S == len(orbs) - 3 + 12 + 24, f"S={S}")
            ok("P'.PAR (f even where e_T+k+k'=3)", npar_odd == 0)
            TALLY[f"P'.orbits violating e_T+k+k'=3 at m={m}"] += nfail_id
            TALLY[f"P'.S value at m={m}: {S}"] += 1
            TALLY["P'.cases"] += 1


done = collections.Counter()
for c in CTL:
    if c["graph"] == "BvLS":
        if done["BvLS"] >= BVLS_LIMIT:
            continue
    done[c["graph"]] += 1
    screen(c)
print("controls screened:", dict(done))
for key in sorted(TALLY):
    print(f"  {key}: {TALLY[key]}")
for n in NOTE:
    print("  NOTE", n)
