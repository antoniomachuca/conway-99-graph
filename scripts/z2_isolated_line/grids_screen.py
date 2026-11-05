#!/usr/bin/env python3
"""Prompt 41, lead 2.2: grids (induced K3xK3) not through a, at a point p of E_e.

For every control involution of the q0 cache:
  - all grids, by method 1 (pairs of lines at each vertex) or method 2 (size-6 components
    of A_N(L) over all lines L, each grid found once per line);
  - the grids through a against the cache K (kind-2 pairs);
  - GT1 (t-fixed grids = grids through a), GT2, GT4, GT5 (k-general), and the k = 14
    statements GT3, GT6 (expected to fail at k = 22);
  - the four W-cells of a grid off a through p avoid E_e (k-general);
  - g_p (grids off a through p), g_p = g_p';
  - M2: the number of twin point lines (mu_p u = u') among the two lines of the grid through
    p; method 1 reads it from the graph, method 2 from the cache star mu_p;
  - degree of L0 = {a,p,p'} in the grid graph at p equals kappa_e.

Usage: python3 -I grids_screen.py CACHE OUT.json --method {1,2}
"""
import argparse
import collections
import hashlib
import itertools
import json
import os
import pickle
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from farline_screen import full_adj  # noqa: E402


def lines_through(adj, x):
    out = []
    seen = set()
    for y in sorted(adj[x]):
        if y in seen:
            continue
        z = adj[x] & adj[y]
        if len(z) != 1:
            raise SystemExit(f"lambda fails at {x},{y}")
        z = next(iter(z))
        seen |= {y, z}
        out.append((y, z))
    return out


def is_grid(adj, H):
    """Induced K3xK3: 9 vertices, 4-regular inside, every edge in a triangle inside,
    non-adjacent pairs have 2 common neighbours inside."""
    H = list(H)
    if len(set(H)) != 9:
        return False
    Hs = set(H)
    for x in H:
        if len(adj[x] & Hs) != 4:
            return False
    for x, y in itertools.combinations(H, 2):
        c = len(adj[x] & adj[y] & Hs)
        if y in adj[x]:
            if c != 1:
                return False
        elif c != 2:
            return False
    return True


def grids_m1(adj):
    G = set()
    for x in range(len(adj)):
        ls = lines_through(adj, x)
        for (y1, y2), (z1, z2) in itertools.combinations(ls, 2):
            c = {}
            ok = True
            for y in (y1, y2):
                for z in (z1, z2):
                    cm = (adj[y] & adj[z]) - {x}
                    if len(cm) != 1:
                        ok = False
                        break
                    c[(y, z)] = next(iter(cm))
                if not ok:
                    break
            if not ok:
                raise SystemExit("mu fails")
            if (c[(y1, z2)] in adj[c[(y1, z1)]] and c[(y2, z2)] in adj[c[(y2, z1)]]
                    and c[(y2, z1)] in adj[c[(y1, z1)]] and c[(y2, z2)] in adj[c[(y1, z2)]]):
                G.add(frozenset({x, y1, y2, z1, z2} | set(c.values())))
    return G


def grids_m2(A, adj):
    from scipy.sparse.csgraph import connected_components
    n = A.shape[0]
    G = collections.Counter()
    lines = set()
    for x in range(n):
        for (y, z) in lines_through(adj, x):
            lines.add(tuple(sorted((x, y, z))))
    for L in lines:
        Ls = set(L)
        N = sorted((adj[L[0]] | adj[L[1]] | adj[L[2]]) - Ls)
        AN = A[np.ix_(N, N)]
        nc, lab = connected_components(AN.astype(np.int8), directed=False)
        for g in range(nc):
            comp = [N[i] for i in np.nonzero(lab == g)[0]]
            if len(comp) == 6:
                G[frozenset(Ls | set(comp))] += 1
    bad = sum(1 for H, c in G.items() if c != 6)
    return set(G), bad, len(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cache")
    ap.add_argument("out")
    ap.add_argument("--method", type=int, choices=(1, 2), required=True)
    args = ap.parse_args()
    C = pickle.load(open(args.cache, "rb"))
    fails = collections.Counter()
    totals = collections.defaultdict(set)
    digest = collections.defaultdict(hashlib.sha256)
    gp_tab = collections.Counter()       # (graph, kappa_e, g_p)
    m2_tab = collections.Counter()       # (graph, kappa_e, #twin point lines in H at p)
    pts_tab = collections.Counter()      # (graph, |H cap N(a)|) for grids off a
    nrec = collections.Counter()
    for ci, c in enumerate(C):
        g = c["graph"]
        m = c["m"]
        f0 = 1 + 2 * m
        A = full_adj(c)
        n = A.shape[0]
        adj = [set(np.nonzero(A[v])[0].tolist()) for v in range(n)]
        nrec[g] += 1
        if args.method == 1:
            grids = grids_m1(adj)
        else:
            grids, bad, nl = grids_m2(A, adj)
            if bad:
                fails["m2_not_six_lines"] += bad
        for H in grids:
            if not is_grid(adj, H):
                fails["not_grid"] += 1
        totals[g].add(len(grids))
        # involution t on the rebuilt graph
        flip = c["flip"]
        t = [0] * n
        for x in range(2 * m):
            t[1 + x] = 1 + (x ^ 1)
        for v in range(len(c["NE"])):
            t[f0 + v] = f0 + int(flip[v])
        Kc = {tuple(sorted(e)) for e in c["K"]}
        kdeg = collections.Counter()
        for (i, j) in Kc:
            kdeg[i] += 1
            kdeg[j] += 1
        Npts = set(range(1, 1 + 2 * m))
        through_a = [H for H in grids if 0 in H]
        Kg = set()
        for H in through_a:
            es = sorted({(x - 1) // 2 for x in H if 1 <= x <= 2 * m})
            if len(es) != 2:
                fails["grid_a_edges"] += 1
                continue
            Kg.add(tuple(es))
        if Kg != Kc:
            fails["K_vs_cache"] += 1
        if len(grids) % 2 != len(Kc) % 2:
            fails["GT4"] += 1
        gp = collections.Counter()
        mu = c["mu"]
        for H in grids:
            tH = frozenset(t[x] for x in H)
            if (tH == H) != (0 in H):
                fails["GT1"] += 1
            if 0 in H:
                continue
            P = H & Npts
            pts_tab[(g, len(P))] += 1
            if H & tH:
                fails["GT2_disjoint"] += 1
            if len(P) > 1:
                fails["GT2_points"] += 1
            if len(P) != 1:
                fails["GT3_k14"] += 1
            # GT5: t-fixed edges between H and tH
            fixed = {frozenset((x, t[x])) for x in H if t[x] in adj[x]}
            if fixed != {frozenset((x, t[x])) for x in P}:
                fails["GT5"] += 1
            # GT6 (k = 14): every vertex of H has exactly one neighbour in tH
            if any(len(adj[x] & tH) != 1 for x in H):
                fails["GT6_k14"] += 1
            if len(P) != 1:
                continue
            pv = next(iter(P))
            p = pv - 1
            gp[p] += 1
            e = p // 2
            # vertices of H over E_e containing p, and the four W-cells
            NE = c["NE"]
            Pv = [x for x in H if x >= f0 and p in NE[x - f0]]
            cellsW = [x for x in H if x >= f0 and p not in NE[x - f0]]
            if len(Pv) != 4 or len(cellsW) != 4:
                fails["shape"] += 1
                continue
            if any((2 * e in NE[x - f0]) or (2 * e + 1 in NE[x - f0]) for x in cellsW):
                fails["cells_in_W"] += 1
            U4 = [next(y for y in NE[x - f0] if y != p) for x in Pv]
            if args.method == 1:
                # twin point lines from the graph: {p,x} ~ {p,x'} inside H
                tw = 0
                for x in Pv:
                    for y in Pv:
                        if x < y and y in adj[x]:
                            ux = next(z for z in NE[x - f0] if z != p)
                            uy = next(z for z in NE[y - f0] if z != p)
                            if ux ^ 1 == uy:
                                tw += 1
            else:
                pairs = {frozenset((u, mu[p][u])) for u in U4}
                if len(pairs) != 2 or set().union(*pairs) != set(U4):
                    fails["U4_mu_pairs"] += 1
                tw = sum(1 for pr in pairs if (min(pr) ^ 1) == max(pr))
            m2_tab[(g, kdeg[e], tw)] += 1
        for x in range(2 * m):
            if gp[x] != gp[x ^ 1]:
                fails["g_p_sym"] += 1
            gp_tab[(g, kdeg[x // 2], gp[x])] += 1
        # grid graph at p: degree of L0 among the lines through p
        for e in range(m):
            pv = 1 + 2 * e
            ls = lines_through(adj, pv)
            L0 = next(l for l in ls if 0 in l)
            deg = 0
            for l in ls:
                if l == L0:
                    continue
                if any(H >= {pv, *L0, *l} for H in through_a):
                    deg += 1
            if deg != kdeg[e]:
                fails["L0_degree"] += 1
        digest[g].update(repr((ci, sorted(sorted(H) for H in grids))).encode())
        if ci % 60 == 0:
            print(f"[{ci}] {g} grids={len(grids)} fails={dict(fails)}", flush=True)
    out = {
        "method": args.method,
        "records": dict(nrec),
        "grid_totals": {g: sorted(v) for g, v in totals.items()},
        "fails": dict(fails),
        "digest": {g: h.hexdigest() for g, h in digest.items()},
        "gp": [[list(k_), v] for k_, v in sorted(gp_tab.items())],
        "m2": [[list(k_), v] for k_, v in sorted(m2_tab.items())],
        "pts": [[list(k_), v] for k_, v in sorted(pts_tab.items())],
    }
    json.dump(out, open(args.out, "w"), indent=0)
    print("records", dict(nrec))
    print("grid totals", out["grid_totals"])
    print("fails", dict(fails))
    print("pts", out["pts"])
    print("gp", out["gp"])
    print("m2", out["m2"])


if __name__ == "__main__":
    main()
