"""Prompt 47, C-L2b: signs of the rook lines avoiding the frame vertex, in every frame (EXPLORED).

  python3 -I -B frame_signs.py
For every vertex A of each control graph (Paley9 skipped: P_T empty), every rook R through A
(rooks_through of rook_lines.py), the K-degrees at A of its two lines through A (rook_count of
tri_screen.py), and the signs of the composites of the four lines of R avoiding A (methods A and B
of tri_screen.py, asserted equal).  Prints a Counter by (graph, A involution-fixed, sorted
(K-degree e, K-degree f), sorted tuple of the four signs).
"""
import os
import pickle
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tri_screen import CACHE, comp_A, comp_B, ctype, rook_count  # noqa: E402
from rook_lines import rooks_through  # noqa: E402


def sgn(ct):
    return -1 if sum(L - 1 for L in ct) % 2 else 1


cnt = Counter()
for g in ("BvLS", "Gamma'", "Gamma3", "Gamma4"):
    adj, res, info = pickle.load(open(os.path.join(CACHE, f"inv_{g}.pkl"), "rb"))
    adj = [set(int(v) for v in s) for s in adj]
    n = len(adj)
    Adj = np.zeros((n, n), dtype=np.int64)
    for u in range(n):
        for v in adj[u]:
            Adj[u, v] = 1
    fixed = {int(a) for a, t, ty in res}
    memo = {}
    for A in range(n):
        for R in rooks_through(adj, A):
            ke = rook_count(adj, A, R[1][0], R[2][0])
            kf = rook_count(adj, A, R[0][1], R[0][2])
            sg = []
            for L in ((R[1][0], R[1][1], R[1][2]), (R[2][0], R[2][1], R[2][2]),
                      (R[0][1], R[1][1], R[2][1]), (R[0][2], R[1][2], R[2][2])):
                key = frozenset(L)
                if key not in memo:
                    pa, pb = comp_A(Adj, *L), comp_B(adj, *L)
                    assert pa == pb
                    memo[key] = sgn(ctype(pa))
                sg.append(memo[key])
            cnt[(g, A in fixed, tuple(sorted((ke, kf))), tuple(sorted(sg)))] += 1
for key in sorted(cnt, key=str):
    print(key, "->", cnt[key])
