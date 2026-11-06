"""Prompt 47, lead 1, C-L1 (iii): Lemma R with the full automorphism group (EXPLORED, 2026-11-06).

  python3 -I -B aut_lines.py [OUTDIR]

Gamma3 and Gamma4 only (the repository has generator files for these two; Gamma' has none, BvLS
and Paley9 have every triangle composite equal to the identity, tri_screen.out).
Aut(G) is enumerated as the closure of the generators in data/controls/*.autgens; its order is
asserted to be the one in the file header, every generator is asserted to be an automorphism of the
edge list, and the edge list is asserted equal to the adjacency of the cached inv_<g>.pkl.
For every triangle T = {A, B, C} and vertex A of T, "Lemma R holds at (T, A)" means: some g in
Aut(G) fixes A, swaps B and C, acts on N_A = N(A) \\ {B, C} as a fixed-point-free involution, and
g o pi_A(T) is a fixed-point-free involution of N_A (pi computed by methods A and B of
tri_screen.py, asserted equal).  Then pi is paired.  Recorded per triangle: paired, Lemma R at
some vertex, and whether T is a line, avoiding a, of a rook through an involution-fixed vertex a
(a K-base line).
"""
import json
import os
import pickle
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tri_screen import CACHE, comp_A, comp_B, ctype, paired  # noqa: E402
from rook_lines import rooks_through  # noqa: E402

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FILES = {"Gamma3": "gamma3_aut864", "Gamma4": "gamma4_aut3888"}
OUT = sys.argv[1] if len(sys.argv) > 1 else "/Users/antoniomachuca/conway_scratch/letter_matchings_p47/tri"


def load_group(stem, adj):
    lines = open(os.path.join(REPO, "data", "controls", stem + ".autgens")).read().splitlines()
    order = int(lines[0].split("=")[1].split(";")[0])
    gens = [tuple(int(v) for v in L.split()) for L in lines[1:] if L.strip()]
    n = len(adj)
    for g in gens:
        assert sorted(g) == list(range(n))
        assert all(g[v] in adj[g[u]] for u in range(n) for v in adj[u])
    ident = tuple(range(n))
    seen = {ident}
    frontier = [ident]
    while frontier:
        new = []
        for h in frontier:
            for g in gens:
                hg = tuple(g[h[v]] for v in range(n))
                if hg not in seen:
                    seen.add(hg)
                    new.append(hg)
        frontier = new
    assert len(seen) == order, (stem, len(seen), order)
    return list(seen)


def main():
    os.makedirs(OUT, exist_ok=True)
    result = {}
    for gname, stem in FILES.items():
        adj, res, info = pickle.load(open(os.path.join(CACHE, f"inv_{gname}.pkl"), "rb"))
        adj = [set(int(v) for v in s) for s in adj]
        n = len(adj)
        E = set()
        for L in open(os.path.join(REPO, "data", "controls", stem + ".edges")):
            if L.strip():
                u, v = map(int, L.split())
                E.add((min(u, v), max(u, v)))
        assert E == {(u, v) for u in range(n) for v in adj[u] if u < v}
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
        tris = [(A, B, C) for A in range(n) for B in adj[A] if B > A for C in adj[A] & adj[B] if C > B]
        cnt = Counter()
        dis = 0
        for (A, B, C) in tris:
            ok_any = False
            pr = None
            for (X, Y, Z) in ((A, B, C), (B, C, A), (C, A, B)):
                pa, pb = comp_A(Adj, X, Y, Z), comp_B(adj, X, Y, Z)
                if pa != pb:
                    dis += 1
                pr = paired(ctype(pa))
                for g in G:
                    if g[X] != X or g[Y] != Z or g[Z] != Y:
                        continue
                    NA = list(pa)
                    if not all(g[y] in pa and g[g[y]] == y and g[y] != y for y in NA):
                        continue
                    h = {y: g[pa[y]] for y in NA}
                    if all(h[h[y]] == y and h[y] != y for y in NA):
                        ok_any = True
                        break
                if ok_any:
                    break
            cnt[(frozenset((A, B, C)) in kline, pr, ok_any)] += 1
        print(gname, "|Aut| =", len(G), "triangles", len(tris), "A/B disagreements", dis)
        print("  (K-base line avoiding a, paired, Lemma R with some g in Aut at some vertex) -> triangles")
        for key in sorted(cnt):
            print("   ", key, "->", cnt[key])
        result[gname] = {str(k): v for k, v in cnt.items()}
    json.dump(result, open(os.path.join(OUT, "aut_lines.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
