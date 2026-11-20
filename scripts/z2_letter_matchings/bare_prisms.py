"""Note 47 §4 recheck: fix(mu) = 2 delta + b at every triangle of the controls (EXPLORED, 2026-11-06).

  python3 -I -B bare_prisms.py
fix(mu) is counted directly as the number of transversal triangles {P, Q, R}, P in X_A, Q in X_B,
R in X_C (no composite map is built; independent of tri_screen.py).  delta is the number of 3 x 3
rook subgraphs containing the triangle (rook_count of tri_screen.py).  b = fix - 2 delta.
Prints a Counter by (graph, delta, fix, b). The fix counts can be compared by hand with the cycle types stored in S/tri/tri_screen.json.
"""
import os
import pickle
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tri_screen import CACHE, GRAPHS, rook_count  # noqa: E402

S = "/Users/antoniomachuca/conway_scratch/letter_matchings_p47"
for g in GRAPHS:
    adj, res, info = pickle.load(open(os.path.join(CACHE, f"inv_{g}.pkl"), "rb"))
    adj = [set(int(v) for v in s) for s in adj]
    n = len(adj)
    tris = [(A, B, C) for A in range(n) for B in adj[A] if B > A for C in adj[A] & adj[B] if C > B]
    cnt, fixc = Counter(), Counter()
    for A, B, C in tris:
        D = {A, B, C}
        XA, XB, XC = adj[A] - D, adj[B] - D, adj[C] - D
        fix = sum(1 for P in XA for Q in adj[P] & XB for R in adj[P] & adj[Q] & XC)
        d = rook_count(adj, A, B, C)
        cnt[(d, fix, fix - 2 * d)] += 1
        fixc[fix] += 1
    print(g, "triangles", len(tris))
    for k in sorted(cnt):
        print("   (delta, fix, b) =", k, "->", cnt[k])
    print("   fix histogram direct:", sorted(fixc.items()))
