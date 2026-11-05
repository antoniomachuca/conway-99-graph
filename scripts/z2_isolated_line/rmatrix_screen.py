#!/usr/bin/env python3
"""Prompt 41, lead 2.3 (candidate C3b): identity (B) at a line e, on the controls.

At p = 2e, with P the points off E_e and W the far vertices avoiding E_e:
  R(z,x) = #{v in W : z in v, x in Phi(v)}                                  (z, x in P)
  formula: R(z,x) = 2 - [x = z] - [x = z'] - [x = mu z] - [x = nu z']        (mu, nu at p)
(common neighbours of the point z and the far vertex {p,x}). Method 1 reads Phi from the
graph (far-far adjacency X); method 2 from the cache Phi. Both compare with the formula on
the cache star, and record the design form of note C3b: H_x = {v : x in Phi(v)} has
degree R(., x), so it is two paths plus cycles when the four reduced points are distinct.

Usage: python3 -I rmatrix_screen.py CACHE OUT.json --method {1,2}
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
    for z in P:
        for x in (z, z ^ 1, mu[z], nu[z ^ 1]):
            F[pos[z], pos[x]] -= 1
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
    tab = collections.Counter()       # (graph, kappa_e, #R=0 cells, #R=1 cells)
    comp = collections.Counter()      # (graph, kappa_e, #path components of H_x, #cycles)
    nrec = collections.Counter()
    for ci, c in enumerate(C):
        g, m, NE, idx = c["graph"], c["m"], c["NE"], c["idx"]
        X = np.asarray(c["X"], dtype=np.int64)
        nrec[g] += 1
        kdeg = collections.Counter()
        for (i, j) in c["K"]:
            kdeg[i] += 1
            kdeg[j] += 1
        for e in range(m):
            p = 2 * e
            P = [x for x in range(2 * m) if x // 2 != e]
            pos = {x: i for i, x in enumerate(P)}
            W = [v for v, (x, y) in enumerate(NE) if x // 2 != e and y // 2 != e]
            if not W:
                continue
            mu = {x: c["mu"][p][x] for x in P}
            nu = {x: c["nu"][p][x] for x in P}
            if args.method == 1:
                Phi = {}
                for v in W:
                    Phi[v] = frozenset(x for x in P if X[idx[tuple(sorted((p, x)))], v])
            else:
                Phi = {v: frozenset(c["phi"][p][v]) for v in W}
            R = np.zeros((len(P), len(P)), dtype=np.int64)
            for v in W:
                for z in NE[v]:
                    for x in Phi[v]:
                        R[pos[z], pos[x]] += 1
            if not np.array_equal(R, formula(P, mu, nu)):
                fails["B_formula"] += 1
            # design form: H_x as a graph on P
            for x in P:
                H = [NE[v] for v in W if x in Phi[v]]
                deg = collections.Counter(q for ed in H for q in ed)
                if any(deg[z] != R[pos[z], pos[x]] for z in P):
                    fails["H_degree"] += 1
                adj = collections.defaultdict(list)
                for (y1, y2) in H:
                    adj[y1].append(y2)
                    adj[y2].append(y1)
                seen, npath, ncyc = set(), 0, 0
                for s in P:
                    if s in seen or not adj[s]:
                        continue
                    stack, compv = [s], []
                    seen.add(s)
                    while stack:
                        u = stack.pop()
                        compv.append(u)
                        for w in adj[u]:
                            if w not in seen:
                                seen.add(w)
                                stack.append(w)
                    if any(len(adj[u]) == 1 for u in compv):
                        npath += 1
                    else:
                        ncyc += 1
                comp[(g, kdeg[e], npath, ncyc)] += 1
            tab[(g, kdeg[e], int((R == 0).sum()), int((R == 1).sum()))] += 1
            digest[g].update(repr((ci, e, R.tolist())).encode())
        if ci % 60 == 0:
            print(f"[{ci}] {g} fails={dict(fails)}", flush=True)
    out = {
        "method": args.method,
        "records": dict(nrec),
        "fails": dict(fails),
        "digest": {g: h.hexdigest() for g, h in digest.items()},
        "tab": [[list(k_), v] for k_, v in sorted(tab.items())],
        "comp": [[list(k_), v] for k_, v in sorted(comp.items())],
    }
    json.dump(out, open(args.out, "w"), indent=0)
    print("records", dict(nrec))
    print("fails", dict(fails))
    for k_, v in sorted(tab.items()):
        print("  (graph, kappa, #R=0, #R=1)", k_, v)
    for k_, v in sorted(comp.items()):
        print("  H_x (graph, kappa, #paths, #cycles)", k_, v)


if __name__ == "__main__":
    main()
