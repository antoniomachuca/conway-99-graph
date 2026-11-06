"""Prompt 47, lead 1, C-L1 (ii): the lines of the K-base rooks (EXPLORED tool, 2026-11-06).

  python3 -I -B rook_lines.py [OUTDIR]

For every cached twin-type involution t (fixed vertex a) of each control graph, and every 3 x 3
rook subgraph R containing a (these are the unordered K bases at a, prompt 47 candidates.md,
Observation G), take the four lines of R that avoid a (Delta_p, Delta_p', Delta_q, Delta_q').
For each such line T record: the cycle type of its composite (methods A and B of tri_screen.py,
asserted equal), paired or not, and which vertices of T are fixed by some cached involution.
Also records how many of the nine vertices of R are involution-fixed.
A second, independent count of the K bases at a uses the pickle q0_ctl.pkl ("K" list) and must
equal the number of rooks through a found here.
"""
import json
import os
import pickle
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tri_screen import CACHE, GRAPHS, comp_A, comp_B, ctype, paired  # noqa: E402

PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"
OUT = sys.argv[1] if len(sys.argv) > 1 else "/Users/antoniomachuca/conway_scratch/letter_matchings_p47/tri"


def rooks_through(adj, a):
    """All 3 x 3 rook subgraphs containing a, as (row, col, grid) with grid[i][j]."""
    lines = []
    for x in adj[a]:
        (x2,) = adj[a] & adj[x]
        if x < x2:
            lines.append((x, x2))
    out = []
    for i, (p, p2) in enumerate(lines):
        for (q, q2) in lines[i + 1:]:
            def cn(u, v):
                s = (adj[u] & adj[v]) - {a}
                assert len(s) == 1
                return next(iter(s))
            u = {(y, z): cn(y, z) for y in (p, p2) for z in (q, q2)}
            g = [[a, q, q2], [p, u[(p, q)], u[(p, q2)]], [p2, u[(p2, q)], u[(p2, q2)]]]
            ok = all(g[r][c1] in adj[g[r][c2]] for r in range(3) for c1 in range(3) for c2 in range(3) if c1 < c2)
            ok = ok and all(g[r1][c] in adj[g[r2][c]] for c in range(3) for r1 in range(3) for r2 in range(3) if r1 < r2)
            ok = ok and all(g[r1][c1] not in adj[g[r2][c2]] for r1 in range(3) for r2 in range(3)
                            for c1 in range(3) for c2 in range(3) if r1 != r2 and c1 != c2)
            if ok:
                out.append(g)
    return out


def main():
    os.makedirs(OUT, exist_ok=True)
    data = pickle.load(open(PKL, "rb"))
    kcount = Counter()
    for c in data:
        kcount[c["graph"]] += len(c["K"])
    cnt, nfix9, rookcount = Counter(), Counter(), Counter()
    disagree = 0
    for gname in GRAPHS:
        adj, res, info = pickle.load(open(os.path.join(CACHE, f"inv_{gname}.pkl"), "rb"))
        adj = [set(int(v) for v in s) for s in adj]
        n = len(adj)
        Adj = np.zeros((n, n), dtype=np.int64)
        for u in range(n):
            for v in adj[u]:
                Adj[u, v] = 1
        fixed = {int(a) for a, t, ty in res}
        for a, t, ty in res:
            a = int(a)
            for g in rooks_through(adj, a):
                rookcount[gname] += 1
                nfix9[(gname, sum(1 for r in g for v in r if v in fixed))] += 1
                lines = [(g[1][0], g[1][1], g[1][2]), (g[2][0], g[2][1], g[2][2]),
                         (g[0][1], g[1][1], g[2][1]), (g[0][2], g[1][2], g[2][2])]
                for (A, B, C) in lines:
                    pa, pb = comp_A(Adj, A, B, C), comp_B(adj, A, B, C)
                    if pa != pb:
                        disagree += 1
                    ct = ctype(pa)
                    nf = sum(1 for v in (A, B, C) if v in fixed)
                    cnt[(gname, nf, paired(ct))] += 1
    print("rooks through involution-fixed a (method: grid search) vs K pairs in pickle (method: q0 data):")
    for gname in GRAPHS:
        print(" ", gname, rookcount[gname], kcount[gname], "equal" if rookcount[gname] == kcount[gname] else "DIFFER")
    print("A/B disagreements:", disagree)
    print("(graph, # involution-fixed vertices of R) -> rooks:")
    for key in sorted(nfix9):
        print(" ", key, "->", nfix9[key])
    print("lines of R avoiding a: (graph, # involution-fixed vertices on the line, paired) -> count:")
    for key in sorted(cnt):
        print(" ", key, "->", cnt[key])
    json.dump({"rooks": dict(rookcount), "kpairs": dict(kcount), "nfix9": {str(k): v for k, v in nfix9.items()},
               "lines": {str(k): v for k, v in cnt.items()}, "disagree": disagree},
              open(os.path.join(OUT, "rook_lines.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
