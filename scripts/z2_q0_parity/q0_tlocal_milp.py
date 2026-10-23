"""T-local integer feasibility at an anchor edge (q0 search).  EXPLORED.

  python3 -I q0_tlocal_milp.py MODE [TIME_LIMIT]

Same options and case split as q0_tlocal_gf2.py (anchor point 0, T = (1, 2, 3), the
edges in SAT carry kind-2 bases {0, s}); all rows are integer equalities and HiGHS
decides 0/1 feasibility.  Extra integer rows (k-general unless marked):
  R6  sum_{v in W} [u in Phi(v)] = 10 for u in P_T  (each {0,u} has 10 neighbours in W);
  CAP (U) at the mate pair over {0, s}, s in T:
      sum_w Q(w, o_{0,2s}) Q(w, o_{0,2s+1}) = 2 - Q_{0s},
      W-part T-local, S0-part [mu_0(2s) = nu_0(2s+1)] + [mu_0(2s+1) = nu_0(2s)];
  R5  (k = 14) sum over orbits of r_s(o) = 30 for each free edge s;
  with the third argument "allB", Step B rows for every own point a in Y and x in P_T.
A case reported infeasible is a computer verdict on a relaxation; it is evidence for a
hand argument, not a proof.  MODE: sat3, sat2.
"""
import itertools
import sys
import time

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csr_matrix

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
MODE = sys.argv[1] if len(sys.argv) > 1 else "sat2"
TL = float(sys.argv[2]) if len(sys.argv) > 2 else 20.0
ALLB = len(sys.argv) > 3 and sys.argv[3] == "allB"   # Step B rows for every own point a in Y
sys.argv = [sys.argv[0], MODE]
import q0_tlocal_gf2 as G  # noqa: E402  (layout, patterns, cases, canon; runs its own loop)


def solve_milp(MU, NU):
    tw = G.tw
    mu0 = lambda z: G.mu0(z, MU)
    nu0 = lambda z: G.nu0(z, NU)
    VARS = []
    for oi, v in enumerate(G.ORB):
        for pat in G.patterns(v):
            A, B = pat
            if len(A) == 2 and mu0(min(A)) == max(A):
                continue
            Bt = frozenset(map(tw, B))
            if len(Bt) == 2 and mu0(min(Bt)) == max(Bt):
                continue
            VARS.append((oi, v, pat))
    nv = len(VARS)
    rows, lo, hi = [], [], []

    def add(fn, rhs):
        r = np.zeros(nv)
        for j, (oi, v, (A, B)) in enumerate(VARS):
            r[j] = sum(fn(u, Au, Bu) for (u, Au, Bu) in G.vterms(v, A, B))
        rows.append(r)
        lo.append(rhs)
        hi.append(rhs)

    for oi in range(len(G.ORB)):
        r = np.array([1.0 if VARS[j][0] == oi else 0.0 for j in range(nv)])
        rows.append(r)
        lo.append(1)
        hi.append(1)
    PT = G.PT
    for S in itertools.combinations(PT, 2):
        Sf = frozenset(S)
        add(lambda u, Au, Bu, Sf=Sf: int(Au == Sf), 1 - int(mu0(S[0]) == S[1]))
    for a in G.Y if ALLB else PT:
        for x in PT:
            if a // 2 == x // 2:
                continue
            add(lambda u, Au, Bu, a=a, x=x: int(a in u and x in Au),
                2 - int(mu0(x) == a) - int(nu0(x) == tw(a)))
    for a in PT:
        add(lambda u, Au, Bu, a=a: int(a in u and a in Au), 1 - int(nu0(a) == tw(a)))
        add(lambda u, Au, Bu, a=a: int(a in u and tw(a) in Au), 1 - int(mu0(a) == tw(a)))
        add(lambda u, Au, Bu, a=a: int(a in Au), 10)                        # R6
    beta = lambda z: tw(nu0(z))
    binv = lambda w: nu0(tw(w))
    mu1 = lambda w: tw(mu0(tw(w)))
    for u in PT:
        for w in PT:
            if w == tw(u):
                rhs = 2 - 2 * int(mu0(u) == nu0(u))
            elif w == beta(u):
                rhs = 1 - int(u == w)
            else:
                rhs = 2 - int(u == w) - int(mu0(u) == binv(w)) - int(beta(u) == mu1(w))
            add(lambda uu, Au, Bu, u=u, w=w: int(u in Au and w in Bu), rhs)
    for s in G.T:
        e, o = 2 * s, 2 * s + 1
        q0s = int(mu0(e) == o) + int(nu0(e) == o)
        s0 = int(mu0(e) == nu0(o)) + int(mu0(o) == nu0(e))
        r = np.zeros(nv)
        for j, (oi, v, (A, B)) in enumerate(VARS):
            Bt = frozenset(map(tw, B))       # Phi(tv) & P_T
            qe = int(e in A) + int(e in Bt)  # Q(o_v, o_{0,e})
            qo = int(o in A) + int(o in Bt)
            r[j] = qe * qo
        rows.append(r)
        lo.append(2 - q0s - s0)
        hi.append(2 - q0s - s0)
    for s in G.FREE:
        Es = (2 * s, 2 * s + 1)
        r = np.zeros(nv)
        for j, (oi, v, (A, B)) in enumerate(VARS):
            r[j] = int(s in {z // 2 for z in v}) + sum(1 for z in Es if z in A) + \
                sum(1 for z in Es if z in B)
        rows.append(r)
        lo.append(30)
        hi.append(30)
    Am = csr_matrix(np.array(rows))
    t0 = time.time()
    res = milp(c=np.zeros(nv), constraints=LinearConstraint(Am, lo, hi),
               integrality=np.ones(nv), bounds=Bounds(0, 1),
               options={"time_limit": TL, "disp": False})
    verdict = {0: "FEASIBLE", 2: "INFEASIBLE"}.get(res.status, f"status{res.status}")
    return nv, len(rows), verdict, time.time() - t0


from collections import Counter
res = Counter()
seen = {}
for MU, NU in G.build_cases():
    ck = G.canon(MU, NU) if G.FREE else ()
    if ck in seen:
        res[seen[ck]] += 1
        continue
    nv, nr, verdict, dt = solve_milp(MU, NU)
    tag = (verdict, int(MU.get(6, 7) == 7) if G.FREE else -1, int(NU.get(6, 7) == 7) if G.FREE else -1)
    seen[ck] = tag
    res[tag] += 1
    print("class", ck, nv, nr, verdict, f"{dt:.1f}s", flush=True)
print("MODE", MODE)
for key, n in sorted(res.items()):
    print(" ", key, n)
