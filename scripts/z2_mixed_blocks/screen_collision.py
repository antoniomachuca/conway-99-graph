"""Screen the collision count of note 33 §4.4 on the q0 controls.  EXPLORED.

  python3 -I screen_collision.py Q0_CTL.pkl

For an anchor e, p in E_e, n = m - 1, W = far vertices disjoint from E_e,
Phi(v) = Phi_p(v), Psi(v) = Phi_{p'}(v), and m_s(v) = |v ∩ E_s| + |Phi(v) ∩ E_s| + |Psi(v) ∩ E_s|.
Each predicted term is a k-general count (lambda = 1, mu = 2 only):

  VPHI_SAME  #{(v,x): x in v ∩ Phi(v)}             = 2(n - |I_e|)
  VPHI_TWIN  #{(v,x): x in v, x' in Phi(v)}         = 2(n - |O_e|)
  VPSI_SAME, VPSI_TWIN                              the same with Psi
  PHI_TWIN   #{v: Phi(v) = E_s}                     = n - |O_e|      (Step A)
  PSI_TWIN   #{v: Psi(v) = E_s}                     = n - |O_e|
  PP_SAME    #{(v,x): x in Phi(v) ∩ Psi(v)}         = 2(n - |I_e|) - zeta_e
  PP_TWIN    #{(v,x): x in Phi(v), x' in Psi(v)}    = 4(n - kappa_e) - 2 tau_e
  COLL       sum_v sum_s C(m_s(v), 2)               = 10(n - kappa_e) + 6 z_e - 2 tau_e - zeta_e

with tau_e  = #{x on Z-edges: nu_p mu_p x = x}
     zeta_e = #{x on Z-edges: nu_p mu_p x = x'} + #{x on Z-edges: mu_p nu_p x = x'}.
"""
import collections
import pickle
import sys

CTL = pickle.load(open(sys.argv[1], "rb"))
T = collections.Counter()
STRAT = collections.Counter()


def check(name, got, want):
    T[name + " n"] += 1
    if got != want:
        T[name + " fail"] += 1


def screen(c):
    m = c["m"]
    n = m - 1
    NE = c["NE"]
    mu, nu, phi = c["mu"], c["nu"], c["phi"]
    tw = lambda z: z ^ 1
    for e in range(m):
        for p in (2 * e, 2 * e + 1):
            q = tw(p)
            others = [s for s in range(m) if s != e]
            out = {s: mu[p][2 * s] == 2 * s + 1 for s in others}
            inn = {s: nu[p][2 * s] == 2 * s + 1 for s in others}
            O = sum(out.values())
            I = sum(inn.values())
            kap = sum(out[s] and inn[s] for s in others)
            Zs = [s for s in others if not out[s] and not inn[s]]
            z = len(Zs)
            zpts = [x for s in Zs for x in (2 * s, 2 * s + 1)]
            tau = sum(nu[p][mu[p][x]] == x for x in zpts)
            zeta = sum(nu[p][mu[p][x]] == tw(x) for x in zpts) + sum(mu[p][nu[p][x]] == tw(x) for x in zpts)
            cnt = collections.Counter()
            coll = 0
            for v, (x, y) in enumerate(NE):
                if x // 2 == e or y // 2 == e:
                    continue
                F, P, V = set(phi[p][v]), set(phi[q][v]), {x, y}
                for a in V:
                    cnt["VPHI_SAME"] += a in F
                    cnt["VPHI_TWIN"] += tw(a) in F
                    cnt["VPSI_SAME"] += a in P
                    cnt["VPSI_TWIN"] += tw(a) in P
                cnt["PHI_TWIN"] += len(F) == 2 and min(F) ^ 1 == max(F)
                cnt["PSI_TWIN"] += len(P) == 2 and min(P) ^ 1 == max(P)
                for a in F:
                    cnt["PP_SAME"] += a in P
                    cnt["PP_TWIN"] += tw(a) in P
                ms = collections.Counter(w // 2 for w in list(V) + list(F) + list(P))
                coll += sum(k * (k - 1) // 2 for k in ms.values())
            check("VPHI_SAME", cnt["VPHI_SAME"], 2 * (n - I))
            check("VPHI_TWIN", cnt["VPHI_TWIN"], 2 * (n - O))
            check("VPSI_SAME", cnt["VPSI_SAME"], 2 * (n - I))
            check("VPSI_TWIN", cnt["VPSI_TWIN"], 2 * (n - O))
            check("PHI_TWIN", cnt["PHI_TWIN"], n - O)
            check("PSI_TWIN", cnt["PSI_TWIN"], n - O)
            check("PP_SAME", cnt["PP_SAME"], 2 * (n - I) - zeta)
            check("PP_TWIN", cnt["PP_TWIN"], 4 * (n - kap) - 2 * tau)
            check("COLL", coll, 10 * (n - kap) + 6 * z - 2 * tau - zeta)
            STRAT[(m, kap, z, O - kap, I - kap)] += 1


for c in CTL:
    T[f"controls m={c['m']}"] += 1
    screen(c)
for k in sorted(T):
    print(f"{k}: {T[k]}")
print("strata (m, kappa, z, a, b): anchors x points")
for k in sorted(STRAT):
    print(f"  {k}: {STRAT[k]}")
