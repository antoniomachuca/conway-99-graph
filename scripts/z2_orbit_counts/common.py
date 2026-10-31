"""Common graph utilities, loaders, and involution reconstruction for z2_orbit_counts.

Supports strongly regular graphs with lambda=1, mu=2, specifically Paley(9),
BvLS(243), Gamma3, Gamma4, and Gamma' (twin243).
"""

from collections import Counter
import gzip
import os
import pickle
from typing import List, Set, Tuple


def load_graph_from_edges(path: str) -> List[Set[int]]:
    """Load a 0-based ASCII edge list file into an adjacency list (list of sets)."""
    with open(path, "r", encoding="utf-8") as f:
        lines = f.read().splitlines()
    edges = [tuple(map(int, line.split())) for line in lines if line.strip()]
    if not edges:
        return []
    n = 1 + max(max(e) for e in edges)
    adj: List[Set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def paley9() -> List[Set[int]]:
    r"""Construct Paley(9) as K_3 \square K_3 with V = {0..8}."""
    coords = [(i, j) for i in range(3) for j in range(3)]
    adj: List[Set[int]] = []
    for a in range(9):
        nbrs = {
            b
            for b in range(9)
            if b != a and (coords[a][0] == coords[b][0] or coords[a][1] == coords[b][1])
        }
        adj.append(nbrs)
    return adj


def load_controls_compact(path: str) -> list:
    """Load data/controls/controls_compact.pkl.gz containing 363 control involutions."""
    with gzip.open(path, "rb") as f:
        data = pickle.load(f)
    return data


def reconstruct_t(adj: List[Set[int]], a: int) -> List[int]:
    """Deterministic O(n) involution reconstructor fixing vertex a.

    For p in N(a), t(p) = twin(p) (unique common neighbor of p and a in N(a)).
    For w in far(a), w has mu=2 neighbors in N(a), say {x, y}.
    Then t(w) is the unique far vertex whose neighbors in N(a) are {t(x), t(y)}.
    """
    n = len(adj)
    t = [0] * n
    t[a] = a
    Na = adj[a]

    twin = {}
    for p in Na:
        common = adj[p] & Na
        assert len(common) == 1, f"Vertex {p} does not have unique twin in N({a})"
        tp = next(iter(common))
        twin[p] = tp
        t[p] = tp

    byp = {}
    far = []
    for w in range(n):
        if w != a and w not in Na:
            far.append(w)
            pr = frozenset(adj[w] & Na)
            assert len(pr) == 2, f"Far vertex {w} does not have mu=2 neighbors in N({a})"
            byp[pr] = w

    for w in far:
        pr = adj[w] & Na
        t_pr = frozenset(twin[x] for x in pr)
        assert t_pr in byp, f"Partner {t_pr} not found for vertex {w}"
        t[w] = byp[t_pr]

    return t


def reimbayev_H0(n: int, k: int) -> int:
    """Reimbayev (arXiv:2409.10620) baseline hexagon count H_0 for srg(n, k, 1, 2)."""
    return n * k * (k - 2) * (2 * k**2 - 21 * k + 53) // 12


def classify_K(K_edges: List[Tuple[int, int]], m: int) -> str:
    """Determine canonical name for line graph K on m vertices."""
    deg = [0] * m
    for u, v in K_edges:
        deg[u] += 1
        deg[v] += 1
    s_deg = tuple(sorted(deg))
    num_e = len(K_edges)

    if m == 2 and num_e == 1 and s_deg == (1, 1):
        return "K2"
    if m == 11 and num_e == 55 and s_deg == (10,) * 11:
        return "K11"
    if m == 11 and num_e == 23 and s_deg == (2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 10):
        return "K1_join_(K4+K2+K4)"
    if m == 11 and num_e == 31 and s_deg == (4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 10):
        return "K1_join_(K6+K4)"
    if num_e == m * (m - 1) // 2:
        return f"K{m}"
    return f"K_m{m}_e{num_e}"


def lines_at(adj: List[Set[int]], a: int) -> List[Tuple[int, int]]:
    """Return the m lines through a as pairs of endpoints in N(a)."""
    lines = []
    seen = set()
    for b in adj[a]:
        if b not in seen:
            (c,) = adj[a] & adj[b]
            seen.add(b)
            seen.add(c)
            lines.append(tuple(sorted((b, c))))
    return sorted(lines)


def grids_at(adj: List[Set[int]], a: int) -> List[frozenset]:
    r"""Enumerate induced K_3 \square K_3 subgraphs containing vertex a.

    For each pair of lines R, C through a, check if their non-shared vertices
    complete to a 3x3 grid.
    """
    lines = lines_at(adj, a)
    out = []
    for i in range(len(lines)):
        for j in range(i + 1, len(lines)):
            R, C = lines[i], lines[j]
            # Verify no cross-edges between R and C
            if any(y in adj[x] for x in R for y in C):
                continue
            g = {}
            for x in R:
                for y in C:
                    common = (adj[x] & adj[y]) - {a}
                    if len(common) != 1:
                        break
                    g[(x, y)] = next(iter(common))
            if len(g) != 4:
                continue
            H = [a, R[0], R[1], C[0], C[1], *g.values()]
            if len(set(H)) != 9:
                continue
            row = {a: 0, R[0]: 0, R[1]: 0, C[0]: 1, C[1]: 2}
            col = {a: 0, R[0]: 1, R[1]: 2, C[0]: 0, C[1]: 0}
            for (x, y), z in g.items():
                row[z] = row[y]
                col[z] = col[x]
            ok = all(
                (u in adj[w]) == ((row[u] == row[w]) != (col[u] == col[w]))
                for u in H
                for w in H
                if u != w
            )
            if ok:
                out.append(frozenset(H))
    return out


def line_graph_K(adj: List[Set[int]], a: int) -> Tuple[int, List[Tuple[int, int]]]:
    """Compute the line graph K on the m lines through a.

    Two lines L_i, L_j form an edge in K iff they lie in a common 3x3 grid.
    Returns (m, K_edges).
    """
    lines = lines_at(adj, a)
    m = len(lines)
    K_edges = []
    for i in range(m):
        for j in range(i + 1, m):
            R, C = lines[i], lines[j]
            if any(y in adj[x] for x in R for y in C):
                continue
            g = {}
            for x in R:
                for y in C:
                    common = (adj[x] & adj[y]) - {a}
                    if len(common) != 1:
                        break
                    g[(x, y)] = next(iter(common))
            if len(g) != 4:
                continue
            H = [a, R[0], R[1], C[0], C[1], *g.values()]
            if len(set(H)) != 9:
                continue
            row = {a: 0, R[0]: 0, R[1]: 0, C[0]: 1, C[1]: 2}
            col = {a: 0, R[0]: 1, R[1]: 2, C[0]: 0, C[1]: 0}
            for (x, y), z in g.items():
                row[z] = row[y]
                col[z] = col[x]
            if all(
                (u in adj[w]) == ((row[u] == row[w]) != (col[u] == col[w]))
                for u in H
                for w in H
                if u != w
            ):
                K_edges.append((i, j))
    return m, K_edges
