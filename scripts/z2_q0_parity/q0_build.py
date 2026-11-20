"""Build the q0 local-data cache from the cached control involutions.  EXPLORED.

  python3 -I q0_build.py REPO IN_DIR OUT.pkl

For every twin-type involution (363 in all) computes the quotient data, the star
maps mu and nu-tilde, and Phi_p / Psi_p for every point p.  Nothing is written
to the repo.
"""
import os
import pickle
import sys

import numpy as np

REPO, IN_DIR, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
sys.path.insert(0, os.path.join(REPO, "scripts"))
import z2_nontwin_controls as nc  # noqa: E402


def build_one(name, adj, a, t):
    q = nc.quotient(adj, a, t)
    mu, nu = nc.star_maps(q)
    nc.check_maps(mu, nu, q["d"]["m"])
    kinds, sigs = nc.row_kinds(q)
    NE, X = q["NE"], q["X"]
    m = q["d"]["m"]
    idx = q["idx"]
    Xa = np.array(X, dtype=np.int8)
    k2 = 2 * m
    F = [[idx[(min(p, z), max(p, z))] if p != z and p // 2 != z // 2 else -1
          for z in range(k2)] for p in range(k2)]
    phi = {}
    psi = {}
    for p in range(k2):
        pt = p ^ 1
        phi[p] = {}
        psi[p] = {}
        rows_p = [Xa[F[p][z]] if F[p][z] >= 0 else None for z in range(k2)]
        rows_t = [Xa[F[pt][z]] if F[pt][z] >= 0 else None for z in range(k2)]
        for v, (x, y) in enumerate(NE):
            if p in (x, y) or pt in (x, y):
                continue
            zs = frozenset(z for z in range(k2)
                           if z // 2 != p // 2 and rows_p[z][v])
            ws = frozenset(z for z in range(k2)
                           if z // 2 != pt // 2 and rows_t[z][v])
            phi[p][v] = zs
            psi[p][v] = ws
    d = q["d"]
    Q = q["Q"]
    reps = [NE[r] for r in q["rep"]]
    base = [frozenset((x // 2, y // 2)) for x, y in reps]
    mate = [next(w for w in range(d["no"]) if w != o and base[w] == base[o]) for o in range(d["no"])]
    K = set()
    for o in range(d["no"]):
        i, j = tuple(base[o])
        if Q[o][mate[o]] == 2:
            K.add((min(i, j), max(i, j)))
    twin_e = [i for i in range(m) if all(
        mu[2 * i][u] == u ^ 1 and nu[2 * i][u] == u ^ 1 for u in mu[2 * i]) and all(
        mu[2 * i + 1][u] == u ^ 1 and nu[2 * i + 1][u] == u ^ 1 for u in mu[2 * i + 1])]
    return dict(graph=name, a=a, m=m, NE=NE, idx=idx, X=Xa, flip=q["flip"], rep=q["rep"],
                d=d, Q=Q, S=q["S"], mu=mu, nu=nu, kinds=kinds, phi=phi, psi=psi,
                K=sorted(K), twin_edges=twin_e)


def main():
    out = []
    for name in ("Paley9", "BvLS", "Gamma'", "Gamma3", "Gamma4"):
        adj, res, info = pickle.load(open(os.path.join(IN_DIR, f"inv_{name}.pkl"), "rb"))
        tw = [(a, t) for a, t, ty in res if ty]
        for j, (a, t) in enumerate(tw):
            out.append(build_one(name, adj, a, t))
        print(name, len(tw), flush=True)
    pickle.dump(out, open(OUT, "wb"))
    print("wrote", OUT, len(out))


if __name__ == "__main__":
    main()
