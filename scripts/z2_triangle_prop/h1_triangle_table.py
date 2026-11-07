"""Prompt 48, H1: per-triangle table for the five cached control graphs (2026-11-06).

  python3 -I -B scripts/z2_triangle_prop/h1_triangle_table.py

Each graph is srg(n, k, 1, 2), loaded from the cached involutions inv_<g>.pkl.
For every triangle D = {A, B, C} (A < B < C):
  X_V = N(V) minus D (k - 2 vertices, inducing a perfect matching); each matching edge {x, y}
  at V gives the link line {V, x, y}.  Two link lines at different vertices are joined if an
  outer vertex of one is adjacent to an outer vertex of the other.  Blocks are the connected
  components of the joined graph; s = number of link lines of a block at each of A, B, C.
  delta(D): rook_count (tri_screen) checked against the number of blocks with s = 1.
  fix(D): fixed points of comp_A (tri_screen) checked against the number of ordered triples
  (P, Q, R), P in X_A, Q in X_B, R in X_C, pairwise adjacent.
  b(D) = fix(D) - 2 delta(D).
  meets_fixed(D): D contains a vertex fixed by a cached involution.
  anchor(D): some such vertex a has t[Y] == Z for the other two vertices Y, Z of D.

Outputs: /Users/antoniomachuca/conway_scratch/triangle_prop_p48/h1/triangles.jsonl (one record
per triangle) and the printed summary.  Failed assertions stop the run.
"""
import json
import os
import pickle
import re
import sys
from collections import Counter, deque

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "z2_letter_matchings")))
from tri_screen import CACHE, GRAPHS, comp_A, rook_count  # noqa: E402

OUT_DIR = "/Users/antoniomachuca/conway_scratch/triangle_prop_p48/h1"
REF = "/Users/antoniomachuca/conway_scratch/letter_matchings_p47/bare_prisms.out"
REF_RE = re.compile(r"^\s+\(delta, fix, b\) = \((-?\d+), (-?\d+), (-?\d+)\) -> (\d+)\s*$")


def load(g):
    adj, res, _info = pickle.load(open(os.path.join(CACHE, f"inv_{g}.pkl"), "rb"))
    adj = [set(int(v) for v in s) for s in adj]
    n = len(adj)
    k = len(adj[0])
    assert all(len(s) == k for s in adj), g
    Adj = np.zeros((n, n), dtype=np.int64)
    for u in range(n):
        for v in adj[u]:
            Adj[u, v] = 1
    assert (Adj == Adj.T).all() and not np.diag(Adj).any(), g
    assert (Adj @ Adj + Adj - (k - 2) * np.eye(n, dtype=np.int64) == 2).all(), g
    invs = {}
    for a, t, _twin in res:
        a = int(a)
        t = [int(v) for v in t]
        assert len(t) == n and all(t[t[v]] == v for v in range(n)), g
        assert [v for v in range(n) if t[v] == v] == [a], g
        invs.setdefault(a, []).append(t)
    return adj, Adj, n, k, invs


def triangles(adj, n, k):
    out = []
    for A in range(n):
        for B in sorted(adj[A]):
            if B <= A:
                continue
            for C in sorted(adj[A] & adj[B]):
                if C > B:
                    out.append((A, B, C))
    assert n * k % 6 == 0 and len(out) == n * k // 6
    return out


def link_lines(adj, k, D):
    lines = []
    for V in D:
        X = adj[V] - set(D)
        assert len(X) == k - 2
        for x in X:
            assert len(adj[x] & X) == 1
        for x in sorted(X):
            y = next(iter(adj[x] & X))
            if x < y:
                lines.append((V, x, y))
    assert len(lines) == 3 * (k - 2) // 2
    return lines


def blocks_numpy(Adj, lines):
    """Method A: Mx from submatrices of Adj, components by BFS on rows of Mx > 0."""
    L = len(lines)
    Mx = np.zeros((L, L), dtype=np.int64)
    for i, (V, x1, x2) in enumerate(lines):
        for j, (W, y1, y2) in enumerate(lines):
            if V != W:
                Mx[i, j] = Adj[np.ix_([x1, x2], [y1, y2])].sum()
    assert (Mx == Mx.T).all()
    comp = [-1] * L
    blocks = []
    for s in range(L):
        if comp[s] >= 0:
            continue
        cid = len(blocks)
        comp[s] = cid
        queue = deque([s])
        members = [s]
        while queue:
            u = queue.popleft()
            for v in np.nonzero(Mx[u] > 0)[0]:
                v = int(v)
                if comp[v] < 0:
                    comp[v] = cid
                    queue.append(v)
                    members.append(v)
        blocks.append(sorted(members))
    return sorted(sorted(b) for b in blocks)


def blocks_sets(adj, lines):
    """Method B: union-find over neighbour sets, no numpy."""
    L = len(lines)
    parent = list(range(L))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for i in range(L):
        V, x1, x2 = lines[i]
        for j in range(i + 1, L):
            W, y1, y2 = lines[j]
            if V == W:
                continue
            if any(y in adj[x] for x in (x1, x2) for y in (y1, y2)):
                parent[find(i)] = find(j)
    groups = {}
    for i in range(L):
        groups.setdefault(find(i), []).append(i)
    return sorted(sorted(g) for g in groups.values())


def process(g, adj, Adj, n, k, invs, tally):
    recs = []
    for D in triangles(adj, n, k):
        A, B, C = D
        lines = link_lines(adj, k, D)
        bA = blocks_numpy(Adj, lines)
        bB = blocks_sets(adj, lines)
        if bA != bB:
            tally["ab"] += 1
        s_vals = []
        for blk in bA:
            cnt = Counter(lines[i][0] for i in blk)
            assert cnt[A] == cnt[B] == cnt[C], (g, D)
            s_vals.append(cnt[A])
        pattern = tuple(sorted(s_vals))
        delta_B = sum(1 for s in s_vals if s == 1)
        delta = rook_count(adj, A, B, C)
        if delta != delta_B:
            tally["ab"] += 1
        perm = comp_A(Adj, A, B, C)
        assert len(perm) == k - 2, (g, D)
        fix_A = sum(1 for y, v in perm.items() if y == v)
        XA, XB, XC = adj[A] - {B, C}, adj[B] - {A, C}, adj[C] - {A, B}
        fix_B = 0
        for P in XA:
            for Q in XB:
                if Q in adj[P]:
                    for R in XC:
                        if R in adj[P] and R in adj[Q]:
                            fix_B += 1
        if fix_A != fix_B:
            tally["ab"] += 1
        fix = fix_A
        b = fix - 2 * delta
        DF = [V for V in D if V in invs]
        meets = bool(DF)
        anchor = False
        for a in DF:
            Y, Z = [W for W in D if W != a]
            if any(t[Y] == Z for t in invs[a]):
                anchor = True
        recs.append({"graph": g, "tri": [A, B, C], "delta": delta, "fix": fix, "b": b,
                     "pattern": list(pattern), "meets_fixed": meets, "anchor": anchor})
    return recs


def parse_ref():
    ref = {}
    cur = None
    for line in open(REF):
        line = line.rstrip("\n")
        if line and not line[0].isspace():
            toks = line.split()
            if toks and toks[0] in GRAPHS:
                cur = toks[0]
            continue
        m = REF_RE.match(line)
        if m and cur:
            d, f, b, c = (int(x) for x in m.groups())
            ref.setdefault(cur, Counter())[(d, f, b)] += c
    return ref


def main():
    os.makedirs(OUT_DIR, exist_ok=True)
    tally = Counter()
    info = {}
    all_recs = {}
    for g in GRAPHS:
        adj, Adj, n, k, invs = load(g)
        info[g] = (n, k, len(triangles(adj, n, k)), len(invs))
        all_recs[g] = process(g, adj, Adj, n, k, invs, tally)
    with open(os.path.join(OUT_DIR, "triangles.jsonl"), "w") as fh:
        for g in GRAPHS:
            for r in all_recs[g]:
                fh.write(json.dumps(r) + "\n")

    print("1. per graph: n, k, triangles, fixed vertices")
    for g in GRAPHS:
        n, k, T, F = info[g]
        print(f"   {g}: n={n} k={k} triangles={T} fixed_vertices={F}")

    print("2. Counter (graph, anchor, meets_fixed, delta, b, pattern) -> count")
    keyc = Counter()
    for g in GRAPHS:
        for r in all_recs[g]:
            keyc[(g, r["anchor"], r["meets_fixed"], r["delta"], r["b"], tuple(r["pattern"]))] += 1
    for key in sorted(keyc):
        print(f"   {key} -> {keyc[key]}")

    print("3. per graph Counter (delta, fix, b)")
    ours = {}
    for g in GRAPHS:
        c = Counter((r["delta"], r["fix"], r["b"]) for r in all_recs[g])
        ours[g] = c
        print(f"   [{g}]")
        for (d, f, b) in sorted(c):
            print(f"   (delta, fix, b) = ({d}, {f}, {b}) -> {c[(d, f, b)]}")
    ref = parse_ref()
    agree = all(ours[g] == ref.get(g, Counter()) for g in GRAPHS)
    print(f"bare_prisms.out agreement: {agree}")
    assert agree

    print("4. per-triangle join counts")
    for g in GRAPHS:
        nb = sum(1 for r in all_recs[g] if r["b"] > 0 and r["meets_fixed"])
        print(f"per-triangle join: triangles with b > 0 that meet a fixed vertex: {nb} ({g})")

    print(f"5. A/B disagreements: {tally['ab']}")
    assert tally["ab"] == 0


if __name__ == "__main__":
    main()
