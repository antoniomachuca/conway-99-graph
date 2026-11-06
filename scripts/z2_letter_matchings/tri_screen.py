"""Prompt 47, lead 1, C-L1: triangle composites in the control graphs (EXPLORED tool, 2026-11-06).

  python3 -I -B tri_screen.py [OUTDIR]

Input: the cached full graphs and involutions ~/conway_scratch/z2_kdeg2_20261023/cache/inv_<g>.pkl
(adj = list of neighbour sets; res = list of (a, t, twin_type) with t an involution fixing only a).
For every triangle T = {A, B, C} and every start vertex A of T:
  N_A = N(A) \\ {B, C};  M_XY(y) = the common neighbour of y and Y other than X;
  pi_A(T) = M_CA o M_BC o M_AB, a permutation of N_A.
Two methods: A from a numpy adjacency matrix, B from the neighbour sets; they must agree.
Recorded per triangle: cycle type of pi (asserted equal for the three start vertices, which are
conjugate), paired (every cycle length an even number of times), identity, the number of 3 x 3 rook
subgraphs containing T as a line, whether T contains a vertex fixed by a cached involution, and
Lemma R at each such vertex (t pi t = pi^-1, t and t pi fixed-point-free on N_A).
Writes OUTDIR/tri_screen.json and prints a summary.
"""
import json
import os
import pickle
import sys
from collections import Counter
from itertools import combinations

import numpy as np

CACHE = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/cache"
OUT = sys.argv[1] if len(sys.argv) > 1 else "/Users/antoniomachuca/conway_scratch/letter_matchings_p47/tri"
GRAPHS = ("Paley9", "BvLS", "Gamma'", "Gamma3", "Gamma4")


def ctype(perm):
    seen, lens = set(), []
    for v in perm:
        if v in seen:
            continue
        L, w = 0, v
        while w not in seen:
            seen.add(w)
            w = perm[w]
            L += 1
        lens.append(L)
    return tuple(sorted(lens))


def paired(ct):
    return all(c % 2 == 0 for c in Counter(ct).values())


# ---- method A: numpy -------------------------------------------------------------
def comp_A(Adj, A, B, C):
    NA = [int(y) for y in np.nonzero(Adj[A])[0] if y not in (B, C)]

    def M(X, Y, y):
        com = [int(v) for v in np.nonzero(Adj[y] & Adj[Y])[0] if v != X]
        assert len(com) == 1
        return com[0]

    return {y: M(C, A, M(B, C, M(A, B, y))) for y in NA}


# ---- method B: neighbour sets ----------------------------------------------------
def comp_B(adj, A, B, C):
    out = {}
    for y in adj[A]:
        if y == B or y == C:
            continue
        z = (adj[y] & adj[B]) - {A}
        assert len(z) == 1
        (z,) = z
        w = (adj[z] & adj[C]) - {B}
        assert len(w) == 1
        (w,) = w
        y2 = (adj[w] & adj[A]) - {C}
        assert len(y2) == 1
        (y2,) = y2
        out[y] = y2
    return out


def rook_count(adj, A, B, C):
    """Number of 3 x 3 rook subgraphs R containing T = {A, B, C} as one of its lines."""
    found = set()
    for D in adj[A] - {B, C}:
        (D2,) = (adj[A] & adj[D]) - set()  # the line partner of D at A
        if D2 in (B, C):
            continue
        rowD = []
        for Dx in (D, D2):
            zb = ((adj[Dx] & adj[B]) - {A})
            zc = ((adj[Dx] & adj[C]) - {A})
            (zb,), (zc,) = zb, zc
            rowD.append((zb, zc))
        (b1, c1), (b2, c2) = rowD
        ok = (c1 in adj[b1]) and (c2 in adj[b2]) and (b2 in adj[b1]) and (c2 in adj[c1])
        if ok:
            found.add(frozenset((D, D2, b1, b2, c1, c2)))
    return len(found)


def main():
    os.makedirs(OUT, exist_ok=True)
    summary = Counter()
    lemmaR = Counter()
    by_graph = {}
    disagree = 0
    for g in GRAPHS:
        adj, res, info = pickle.load(open(os.path.join(CACHE, f"inv_{g}.pkl"), "rb"))
        adj = [set(int(v) for v in s) for s in adj]
        n = len(adj)
        Adj = np.zeros((n, n), dtype=np.int64)
        for u in range(n):
            for v in adj[u]:
                Adj[u, v] = 1
        k = len(adj[0])
        assert (Adj == Adj.T).all() and not np.diag(Adj).any()
        assert (Adj @ Adj + Adj - (k - 2) * np.eye(n, dtype=np.int64) == 2).all(), g
        invs = {}
        for a, t, ty in res:
            t = [int(v) for v in t]
            assert all(t[t[v]] == v for v in range(n)) and [v for v in range(n) if t[v] == v] == [a]
            assert all(t[v] in adj[t[u]] for u in range(n) for v in adj[u])
            invs[int(a)] = t
        tris = [(A, B, C) for A in range(n) for B in adj[A] if B > A for C in adj[A] & adj[B] if C > B]
        assert len(tris) == n * k // 6
        cnt = Counter()
        for (A, B, C) in tris:
            types = set()
            for (X, Y, Z) in ((A, B, C), (B, C, A), (C, A, B)):
                pa = comp_A(Adj, X, Y, Z)
                pb = comp_B(adj, X, Y, Z)
                if pa != pb:
                    disagree += 1
                types.add(ctype(pa))
            assert len(types) == 1
            ct = types.pop()
            rc = rook_count(adj, A, B, C)
            fixv = [V for V in (A, B, C) if V in invs]
            for V in fixv:
                Y, Z = [W for W in (A, B, C) if W != V]
                t = invs[V]
                assert t[Y] == Z
                pi = comp_B(adj, V, Y, Z)
                rev = all(t[pi[t[y]]] == [x for x in pi if pi[x] == y][0] for y in pi)
                fpf_t = all(t[y] != y for y in pi)
                fpf_tpi = all(t[pi[y]] != y for y in pi)
                lemmaR[(g, rev, fpf_t, fpf_tpi)] += 1
            key = (g, rc, len(fixv) > 0, paired(ct), ct == tuple([1] * len(ct)))
            cnt[key] += 1
            summary[(g, rc, len(fixv) > 0, paired(ct))] += 1
            by_graph.setdefault(g, Counter())[str(ct)] += 1
        print(g, "n", n, "k", k, "triangles", len(tris), "involution-fixed vertices", len(invs))
        for key in sorted(cnt):
            print("  (graph, rooks through T, T meets an inv-fixed vertex, paired, identity)", key, "->", cnt[key])
    print("A/B disagreements:", disagree)
    print("Lemma R at involution-fixed vertices (graph, t pi t = pi^-1, t fpf, t pi fpf):")
    for key in sorted(lemmaR):
        print(" ", key, "->", lemmaR[key])
    json.dump({"summary": {str(k): v for k, v in summary.items()},
               "lemmaR": {str(k): v for k, v in lemmaR.items()},
               "ctypes": {g: dict(c) for g, c in by_graph.items()},
               "disagree": disagree}, open(os.path.join(OUT, "tri_screen.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
