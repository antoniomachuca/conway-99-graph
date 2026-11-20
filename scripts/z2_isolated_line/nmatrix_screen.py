#!/usr/bin/env python3
"""Prompt 41, lead 2.3 (candidate C3): the cross count at a line e, on the controls.

At p = 2e, with P the points off E_e and W the far vertices avoiding E_e:
  N_xz = #{v in W : {p,x} ~ v ~ {p',z'}}                                   (x, z in P)
  formula: N_xz = 2 - [z = nu x] - [z = x'] - [z = nu mu x] - [z = mu nu x]  (mu, nu at p)
  N = sum_{v in W} 1_{Phi(v)} 1_{Phi(tv)}^T,  Phi(v) = {x : {p,x} ~ v}.
Method 1 counts N in the graph (common neighbours, far-far adjacency X) and reads mu, nu
and Phi from the graph. Method 2 builds N from the cache Phi and flip. Both compare with the
formula on the cache star (mu, nu) and check
  N0  no far vertex adjacent to its t-image (method 1: X; method 2: nu fixed-point-free),
  N1  Phi is a bijection from W onto the non-mu-pairs,
  N3  sigma = Phi t Phi^-1 is fixed-point-free,
  N4  N_xx = 2 - 2[x in Fix], Fix = {x : mu x = nu x}, and the number of orbits {T, sigma T}
      with |T cap sigma T| = 1 equals |P - Fix|.

Usage: python3 -I nmatrix_screen.py CACHE OUT.json --method {1,2}
"""
import argparse
import collections
import hashlib
import json
import pickle

import numpy as np


def formula(P, mu, nu):
    pos = {x: i for i, x in enumerate(P)}
    n = len(P)
    F = np.full((n, n), 2, dtype=np.int64)
    for x in P:
        i = pos[x]
        for z in (nu[x], x ^ 1, nu[mu[x]], mu[nu[x]]):
            F[i, pos[z]] -= 1
    return F


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cache")
    ap.add_argument("out")
    ap.add_argument("--method", type=int, choices=(1, 2), required=True)
    args = ap.parse_args()
    C = pickle.load(open(args.cache, "rb"))
    fails = collections.Counter()
    digest = collections.defaultdict(hashlib.sha256)
    tab = collections.Counter()       # (graph, kappa_e, |Fix|, #zero cells, #one cells)
    nrec = collections.Counter()
    for ci, c in enumerate(C):
        g, m, NE, idx = c["graph"], c["m"], c["NE"], c["idx"]
        X = np.asarray(c["X"], dtype=np.int64)
        flip = [int(f) for f in c["flip"]]
        nrec[g] += 1
        kdeg = collections.Counter()
        for (i, j) in c["K"]:
            kdeg[i] += 1
            kdeg[j] += 1
        if args.method == 1:
            if any(X[v, flip[v]] for v in range(len(NE))):
                fails["N0"] += 1
        for e in range(m):
            p, pp = 2 * e, 2 * e + 1
            P = [x for x in range(2 * m) if x // 2 != e]
            pos = {x: i for i, x in enumerate(P)}
            W = [v for v, (x, y) in enumerate(NE) if x // 2 != e and y // 2 != e]
            if not W:
                continue
            mu_c = {x: c["mu"][p][x] for x in P}
            nu_c = {x: c["nu"][p][x] for x in P}
            Fm = formula(P, mu_c, nu_c)

            def far(x, y):
                return idx[tuple(sorted((x, y)))]

            if args.method == 1:
                A1 = np.array([[X[far(p, x), v] for v in W] for x in P])
                A2 = np.array([[X[far(pp, z ^ 1), v] for v in W] for z in P])
                N = A1 @ A2.T
                mu = {x: next(y for y in P if X[far(p, x), far(p, y)]) for x in P}
                nu = {x: next(w for w in P if X[far(p, x), far(pp, w ^ 1)]) for x in P}
                if mu != mu_c or nu != nu_c:
                    fails["star_graph_vs_cache"] += 1
                Phi = {v: frozenset(P[i] for i in np.nonzero(A1[:, k])[0]) for k, v in enumerate(W)}
            else:
                mu, nu = mu_c, nu_c
                if any(nu[x] == x for x in P):
                    fails["N0"] += 1
                Phi = {v: frozenset(c["phi"][p][v]) for v in W}
                N = np.zeros((len(P), len(P)), dtype=np.int64)
                for v in W:
                    for x in Phi[v]:
                        for z in Phi[flip[v]]:
                            N[pos[x], pos[z]] += 1
            if not np.array_equal(N, Fm):
                fails["N2_formula"] += 1
            # N1
            imgs = list(Phi.values())
            if (any(len(S) != 2 for S in imgs) or len(set(imgs)) != len(imgs)
                    or any(mu[min(S)] == max(S) for S in imgs if len(S) == 2)):
                fails["N1"] += 1
            # N3, N4
            if any(Phi[v] == Phi[flip[v]] for v in W):
                fails["N3_sigma_fpf"] += 1
            Fix = {x for x in P if mu[x] == nu[x]}
            if any(N[pos[x], pos[x]] != 2 - 2 * (x in Fix) for x in P):
                fails["N4_diag"] += 1
            touch = sum(1 for v in W if len(Phi[v] & Phi[flip[v]]) == 1) // 2
            if touch != len(P) - len(Fix):
                fails["N4_touch"] += 1
            kap = sum(1 for s in range(m) if s != e and mu[2 * s] == 2 * s + 1 and nu[2 * s] == 2 * s + 1)
            if kap != kdeg[e]:
                fails["kappa_star_vs_K"] += 1
            nz = int((N == 0).sum())
            n1 = int((N == 1).sum())
            tab[(g, kap, len(Fix), nz, n1)] += 1
            digest[g].update(repr((ci, e, N.tolist())).encode())
        if ci % 60 == 0:
            print(f"[{ci}] {g} fails={dict(fails)}", flush=True)
    out = {
        "method": args.method,
        "records": dict(nrec),
        "fails": dict(fails),
        "digest": {g: h.hexdigest() for g, h in digest.items()},
        "tab": [[list(k_), v] for k_, v in sorted(tab.items())],
    }
    json.dump(out, open(args.out, "w"), indent=0)
    print("records", dict(nrec))
    print("fails", dict(fails))
    for k_, v in sorted(tab.items()):
        print("  (graph, kappa, |Fix|, #N=0, #N=1)", k_, v)


if __name__ == "__main__":
    main()
