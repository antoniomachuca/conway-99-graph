"""Prompt 47, lead 1: cycle types of the triangle classes of aut_lines.py (Gamma3, Gamma4).

  python3 -I -B aut_lines_types.py
Same definitions and methods as aut_lines.py; prints a Counter by
(graph, K-base line avoiding a, paired, Lemma R, cycle type, # g in Aut stabilizing T setwise).
"""
import os
import pickle
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tri_screen import CACHE, comp_A, comp_B, ctype, paired  # noqa: E402
from rook_lines import rooks_through  # noqa: E402
from aut_lines import FILES, load_group  # noqa: E402

for gname, stem in FILES.items():
    adj, res, info = pickle.load(open(os.path.join(CACHE, f"inv_{gname}.pkl"), "rb"))
    adj = [set(int(v) for v in s) for s in adj]
    n = len(adj)
    G = load_group(stem, adj)
    Adj = np.zeros((n, n), dtype=np.int64)
    for u in range(n):
        for v in adj[u]:
            Adj[u, v] = 1
    kline = set()
    for a, t, ty in res:
        for g in rooks_through(adj, int(a)):
            for L in ((g[1][0], g[1][1], g[1][2]), (g[2][0], g[2][1], g[2][2]),
                      (g[0][1], g[1][1], g[2][1]), (g[0][2], g[1][2], g[2][2])):
                kline.add(frozenset(L))
    cnt = Counter()
    for A in range(n):
        for B in adj[A]:
            if B <= A:
                continue
            for C in adj[A] & adj[B]:
                if C <= B:
                    continue
                T = frozenset((A, B, C))
                stab = sum(1 for g in G if frozenset((g[A], g[B], g[C])) == T)
                ok_any, ct = False, None
                for (X, Y, Z) in ((A, B, C), (B, C, A), (C, A, B)):
                    pa, pb = comp_A(Adj, X, Y, Z), comp_B(adj, X, Y, Z)
                    assert pa == pb
                    ct = ctype(pa)
                    for g in G:
                        if g[X] != X or g[Y] != Z or g[Z] != Y:
                            continue
                        if not all(g[y] in pa and g[g[y]] == y and g[y] != y for y in pa):
                            continue
                        h = {y: g[pa[y]] for y in pa}
                        if all(h[h[y]] == y and h[y] != y for y in pa):
                            ok_any = True
                            break
                    if ok_any:
                        break
                cnt[(gname, T in kline, paired(ct), ok_any, ct, stab)] += 1
    for key in sorted(cnt, key=str):
        print(key, "->", cnt[key])
