"""Screen the star-consistency identities used by global_anchor.py.  EXPLORED.

  python3 -I screen_pins.py Q0_CTL.pkl

Cache: the q0 control cache (363 involutions; see scripts/z2_q0_parity/q0_build.py).
All identities are k-general readings of one adjacency bit from two places.

  NUDEF  nu[p][u] = w' where {p,u} ~ {p',w}            (definition check)
  ODDMU  mu_{p'}(x) = mu_p(x')'                          (flip)
  ODDNU  nu_{p'}(x) = nu_p(x')'                          (flip)
  CROSS  nu_p(u) = u'  iff  mu_u(p) = p'                 (bit {p,u} ~ {p',u})
  PIN1   x  in Phi_u({x,y})  iff  mu_x(u) = y            (bit {u,x} ~ {x,y})
  PIN2   x' in Phi_u({x,y})  iff  nu_x(y) = u'           (bit {u,x'} ~ {x,y})
  MUFPF  mu_p, nu_p are fixed-point-free involutions
"""
import collections
import pickle
import sys

import numpy as np

CTL = pickle.load(open(sys.argv[1], "rb"))
T = collections.Counter()


def screen(c):
    m = c["m"]
    k2 = 2 * m
    NE = c["NE"]
    idx = c["idx"]
    X = np.asarray(c["X"], dtype=np.int64)
    mu, nu, phi = c["mu"], c["nu"], c["phi"]
    tw = lambda z: z ^ 1

    def far(x, y):
        return idx[(min(x, y), max(x, y))]

    for p in range(k2):
        for u in mu[p]:
            T["MUFPF n"] += 1
            if mu[p][mu[p][u]] != u or mu[p][u] == u or nu[p][nu[p][u]] != u or nu[p][u] == u:
                T["MUFPF fail"] += 1
            # NUDEF: the unique w with {p,u} ~ {p',w}
            ws = [w for w in range(k2) if w // 2 != p // 2 and X[far(p, u), far(tw(p), w)]]
            T["NUDEF n"] += 1
            if len(ws) != 1 or nu[p][u] != tw(ws[0]):
                T["NUDEF fail"] += 1
            T["ODD n"] += 1
            if mu[tw(p)][u] != tw(mu[p][tw(u)]) or nu[tw(p)][u] != tw(nu[p][tw(u)]):
                T["ODD fail"] += 1
            T["CROSS n"] += 1
            if (nu[p][u] == tw(u)) != (mu[u][p] == tw(p)):
                T["CROSS fail"] += 1
    for u in range(k2):
        for v, (x, y) in enumerate(NE):
            if x // 2 == u // 2 or y // 2 == u // 2:
                continue
            P = phi[u][v]
            for a, b in ((x, y), (y, x)):
                T["PIN n"] += 1
                if (a in P) != (mu[a][u] == b):
                    T["PIN1 fail"] += 1
                if (tw(a) in P) != (nu[a][b] == tw(u)):
                    T["PIN2 fail"] += 1


for c in CTL:
    T[f"controls m={c['m']}"] += 1
    screen(c)
for k in sorted(T):
    print(f"{k}: {T[k]}")
