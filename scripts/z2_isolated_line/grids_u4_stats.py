#!/usr/bin/env python3
"""Prompt 41, lead 2.2 follow-up: how a grid off a through p sits against the labels at e.

For each grid H not through a with H cap N(a) = {p} (p = 2e or 2e+1), let U4 be the four
points u with {p,u} in H. Record
  kU4   = #{u in U4 : edge(u) in K_e},
  nuU4  = #{u in U4 : nu_p(u) in U4},
  fixU4 = #{u in U4 : mu_p(u) = nu_p(u)},
  twin  = #{u in U4 : u' in U4}.
Method 1 reads K_e from the grids through a and nu_p, mu_p from the graph; method 2 reads
them from the cache (K, mu, nu). A property that holds on every control and fails at
kappa_e = 0 would be a mechanism for C2a.

Usage: python3 -I grids_u4_stats.py CACHE OUT.json --method {1,2}
"""
import argparse
import collections
import json
import os
import pickle
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from farline_screen import full_adj  # noqa: E402
from grids_screen import grids_m1  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cache")
    ap.add_argument("out")
    ap.add_argument("--method", type=int, choices=(1, 2), required=True)
    args = ap.parse_args()
    C = pickle.load(open(args.cache, "rb"))
    tab = collections.Counter()
    for c in C:
        g, m = c["graph"], c["m"]
        f0 = 1 + 2 * m
        A = full_adj(c)
        n = A.shape[0]
        adj = [set(np.nonzero(A[v])[0].tolist()) for v in range(n)]
        NE = c["NE"]
        idx = c["idx"]
        grids = grids_m1(adj)
        if args.method == 1:
            Ke = collections.defaultdict(set)
            for H in grids:
                if 0 in H:
                    es = sorted({(x - 1) // 2 for x in H if 1 <= x <= 2 * m})
                    Ke[es[0]].add(es[1])
                    Ke[es[1]].add(es[0])

            def far(x, y):
                return f0 + idx[tuple(sorted((x, y)))]

            def mu(p, u):
                z = (adj[1 + p] & adj[far(p, u)]) - {1 + p}
                w = next(iter(z))
                return next(q for q in NE[w - f0] if q != p)

            def nu(p, u):
                # nu_p(u) = w iff {p,u} ~ {p', w'}
                pp = p ^ 1
                for y in range(2 * m):
                    if y // 2 in (p // 2,):
                        continue
                    if far(pp, y) in adj[far(p, u)]:
                        return y ^ 1
                raise SystemExit("nu")
        else:
            Ke = collections.defaultdict(set)
            for (i, j) in c["K"]:
                Ke[i].add(j)
                Ke[j].add(i)

            def mu(p, u):
                if p % 2 == 0:
                    return c["mu"][p][u]
                return c["mu"][p ^ 1][u ^ 1] ^ 1      # ODD

            def nu(p, u):
                if p % 2 == 0:
                    return c["nu"][p][u]
                return c["nu"][p ^ 1][u ^ 1] ^ 1      # ODD
        kdeg = {e: len(Ke[e]) for e in range(m)}
        for H in grids:
            if 0 in H:
                continue
            P = [x - 1 for x in H if 1 <= x <= 2 * m]
            if len(P) != 1:
                continue
            p = P[0]
            e = p // 2
            U4 = [next(q for q in NE[x - f0] if q != p) for x in H if x >= f0 and p in NE[x - f0]]
            kU4 = sum(1 for u in U4 if u // 2 in Ke[e])
            nuU4 = sum(1 for u in U4 if nu(p, u) in U4)
            fixU4 = sum(1 for u in U4 if mu(p, u) == nu(p, u))
            twin = sum(1 for u in U4 if (u ^ 1) in U4)
            tab[(g, kdeg[e], kU4, nuU4, fixU4, twin)] += 1
    rows = [[list(k_), v] for k_, v in sorted(tab.items())]
    json.dump({"method": args.method, "rows": rows}, open(args.out, "w"))
    agg = collections.defaultdict(collections.Counter)
    for (g, kap, kU4, nuU4, fixU4, twin), v in tab.items():
        agg["kU4"][kU4] += v
        agg["nuU4"][nuU4] += v
        agg["fixU4"][fixU4] += v
        agg["twin"][twin] += v
        agg[("kU4_by_kappa", g, kap)][kU4] += v
    for key, ctr in sorted(agg.items(), key=lambda kv: str(kv[0])):
        print(key, dict(sorted(ctr.items())))


if __name__ == "__main__":
    main()
