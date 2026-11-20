"""Prompt 47, Observation F: K-degrees of lines in every vertex frame (EXPLORED tool, 2026-11-06).

  python3 -I -B kdeg_frames.py
For every vertex A of each control graph and every line {B, C} through A, the K-degree is counted
twice: method A from rooks_through(adj, A) of rook_lines.py (grid search at A), method B from
rook_count(adj, A, B, C) of tri_screen.py (rooks containing the triangle as a line).  Asserted equal.
Prints, per graph and per "A fixed by a cached twin-type involution", the Counter of the sorted
K-degree profile at A and the number of lines violating PL (K-degree ≢ m - 1 mod 2).
"""
import os
import pickle
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tri_screen import CACHE, GRAPHS, rook_count  # noqa: E402
from rook_lines import rooks_through  # noqa: E402

for g in GRAPHS:
    adj, res, info = pickle.load(open(os.path.join(CACHE, f"inv_{g}.pkl"), "rb"))
    adj = [set(int(v) for v in s) for s in adj]
    n, k = len(adj), len(adj[0])
    m = k // 2
    fixed = {int(a) for a, t, ty in res}
    prof, viol, kd1 = Counter(), Counter(), Counter()
    for A in range(n):
        lines = sorted({tuple(sorted((x, next(iter(adj[A] & adj[x]))))) for x in adj[A]})
        assert len(lines) == m
        degA = Counter()
        for R in rooks_through(adj, A):
            degA[tuple(sorted((R[1][0], R[2][0])))] += 1
            degA[tuple(sorted((R[0][1], R[0][2])))] += 1
        degB = {L: rook_count(adj, A, L[0], L[1]) for L in lines}
        assert all(degA[L] == degB[L] for L in lines), (g, A)
        fx = A in fixed
        prof[(fx, tuple(sorted(degB.values())))] += 1
        viol[fx] += sum(1 for L in lines if (degB[L] - (m - 1)) % 2)
        kd1[fx] += sum(1 for L in lines if degB[L] == 1)
    print(g, "m", m, "vertices", n, "involution-fixed", len(fixed))
    for key in sorted(prof):
        print("   (A involution-fixed, sorted K-degrees at A)", key, "->", prof[key])
    print("   lines violating PL: fixed A", viol[True], "| other A", viol[False],
          "; lines of K-degree 1: fixed A", kd1[True], "| other A", kd1[False])
