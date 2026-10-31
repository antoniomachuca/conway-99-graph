"""Method 1: Direct combinatorial / search-based substructure and involution counting.

Computes global counts and per-involution fixed counts on positive control graphs
(Paley(9), BvLS(243), Gamma3, Gamma4, Gamma'/twin243) using pure combinatorial search.
"""

import argparse
from collections import Counter
import csv
import os
import sys
import time
from typing import Dict, List, Set, Tuple

# Support running directly or as module
HERE = os.path.dirname(os.path.abspath(__file__))
REPO_SCRIPTS = os.path.dirname(HERE)
if REPO_SCRIPTS not in sys.path:
    sys.path.insert(0, REPO_SCRIPTS)

from z2_orbit_counts.common import (  # noqa: E402
    classify_K,
    grids_at,
    line_graph_K,
    load_controls_compact,
    load_graph_from_edges,
    paley9,
    reconstruct_t,
    reimbayev_H0,
)


def find_triangles(adj: List[Set[int]]) -> List[frozenset]:
    """Enumerate all triangles K_3 in the graph."""
    n = len(adj)
    triangles = []
    for u in range(n):
        for v in adj[u]:
            if v > u:
                for w in adj[u] & adj[v]:
                    if w > v:
                        triangles.append(frozenset((u, v, w)))
    return triangles


def count_induced_c4(adj: List[Set[int]]) -> int:
    """Count induced 4-cycles by non-adjacent pairs and their common neighbors."""
    n = len(adj)
    count = 0
    for u in range(n):
        for v in range(u + 1, n):
            if v not in adj[u]:
                cn = sorted(adj[u] & adj[v])
                if len(cn) == 2:
                    x, y = cn
                    # Canonical ordering on diagonals to count each C4 exactly once
                    if (u, v) < (x, y):
                        count += 1
    return count


def count_induced_c5(adj: List[Set[int]]) -> int:
    """Count induced 5-cycles by search over chordless paths."""
    n = len(adj)
    raw_count = 0
    for u in range(n):
        adj_u = adj[u]
        for v in adj_u:
            if v <= u:
                continue
            adj_v = adj[v]
            # w in N(u) \ (N(v) + v)
            for w in adj_u:
                if w == v or w in adj_v:
                    continue
                adj_w = adj[w]
                # z in N(v) \ (N(u) + N(w) + u + w)
                for z in adj_v:
                    if z == u or z == w or z in adj_u or z in adj_w:
                        continue
                    # Common neighbors of w and z outside {u, v} and non-adjacent to u, v
                    for x in adj_w & adj[z]:
                        if x != u and x != v and x not in adj_u and x not in adj_v:
                            raw_count += 1
    # Each undirected 5-cycle is traversed once per edge (5 edges) with fixed u < v
    return raw_count // 5


def count_induced_c6(adj: List[Set[int]]) -> int:
    """Count induced 6-cycles (hexagons) by DFS chordless path extension."""
    n = len(adj)
    c6_count = 0
    for v0 in range(n):
        adj0 = adj[v0]
        for v1 in adj0:
            if v1 <= v0:
                continue
            adj1 = adj[v1]
            for v2 in adj1:
                if v2 <= v0 or v2 in adj0:
                    continue
                adj2 = adj[v2]
                for v3 in adj2:
                    if v3 <= v0 or v3 in adj0 or v3 in adj1:
                        continue
                    adj3 = adj[v3]
                    for v4 in adj3:
                        if v4 <= v0 or v4 in adj0 or v4 in adj1 or v4 in adj2:
                            continue
                        for v5 in adj[v4] & adj0:
                            if (
                                v5 > v1
                                and v5 not in adj1
                                and v5 not in adj2
                                and v5 not in adj3
                            ):
                                c6_count += 1
    return c6_count


def count_grids_global(adj: List[Set[int]]) -> int:
    r"""Count total induced 3x3 grids (K_3 \square K_3) in the graph."""
    n = len(adj)
    all_grids = set()
    for a in range(n):
        for g in grids_at(adj, a):
            all_grids.add(g)
    return len(all_grids)


def count_disjoint_triangles_and_n3(
    adj: List[Set[int]], triangles: List[frozenset]
) -> Tuple[int, int, Dict[int, int]]:
    """Compute cross-edge distribution on disjoint triangle pairs.

    Returns (n3_disjoint_2edges, prism_K2xK3_3edges, cross_edge_distribution).
    """
    dist: Counter = Counter()
    n3 = 0
    prisms = 0
    num_t = len(triangles)
    for i in range(num_t):
        t1 = triangles[i]
        for j in range(i + 1, num_t):
            t2 = triangles[j]
            if not (t1 & t2):
                e = sum(1 for x in t1 for y in t2 if y in adj[x])
                dist[e] += 1
                if e == 2:
                    n3 += 1
                elif e == 3:
                    prisms += 1
    return n3, prisms, dict(sorted(dist.items()))


def count_intersecting_lines_cross_edges(adj: List[Set[int]]) -> Dict[int, int]:
    """Tabulate cross-edge counts between non-shared vertices of intersecting lines."""
    n = len(adj)
    dist: Counter = Counter()
    for a in range(n):
        # Lines at a
        seen = set()
        lines = []
        for b in adj[a]:
            if b not in seen:
                (c,) = adj[a] & adj[b]
                seen.add(b)
                seen.add(c)
                lines.append((b, c))
        # Pairs of lines intersecting at a
        for i in range(len(lines)):
            R = lines[i]
            for j in range(i + 1, len(lines)):
                C = lines[j]
                e = sum(1 for x in R for y in C if y in adj[x])
                dist[e] += 1
    return dict(sorted(dist.items()))


def count_induced_k13(adj: List[Set[int]]) -> int:
    """Count induced claws K_{1,3} by independent set search in neighborhoods."""
    n = len(adj)
    count = 0
    for a in range(n):
        # Partition N(a) into matching edges
        seen = set()
        edges = []
        for b in adj[a]:
            if b not in seen:
                (c,) = adj[a] & adj[b]
                seen.add(b)
                seen.add(c)
                edges.append((b, c))
        m = len(edges)
        # Choosing 3 edges and 1 vertex from each edge
        for i in range(m):
            for j in range(i + 1, m):
                for k_idx in range(j + 1, m):
                    e1, e2, e3 = edges[i], edges[j], edges[k_idx]
                    for x in e1:
                        for y in e2:
                            for z in e3:
                                if y not in adj[x] and z not in adj[x] and z not in adj[y]:
                                    count += 1
    return count


def count_induced_p4(adj: List[Set[int]]) -> int:
    """Count induced paths P_4 by extending central edges."""
    n = len(adj)
    count = 0
    for u in range(n):
        for v in adj[u]:
            if v > u:
                Nu = adj[u] - adj[v] - {v}
                Nv = adj[v] - adj[u] - {u}
                for x in Nu:
                    for y in Nv:
                        if x != y and x not in adj[y]:
                            count += 1
    return count


def count_fixed_c6_search(adj: List[Set[int]], t: List[int], a: int) -> int:
    """Combinatorial search for t-fixed induced 6-cycles."""
    n = len(adj)
    pairs = [(u, t[u]) for u in range(n) if u < t[u]]
    pair_of = {u: i for i, (u, v) in enumerate(pairs)}
    pair_of.update({v: i for i, (u, v) in enumerate(pairs)})

    # Adjacency between pairs avoiding a
    pair_edges = [set() for _ in range(len(pairs))]
    for i, (u, v) in enumerate(pairs):
        for w in adj[u]:
            if w != v and w != a:
                j = pair_of[w]
                if j > i:
                    pair_edges[i].add(j)

    # Type 1: Triangle of 3 non-edge pairs
    tri_pairs = []
    for p1 in range(len(pairs)):
        for p2 in pair_edges[p1]:
            for p3 in pair_edges[p1] & pair_edges[p2]:
                if p3 > p2:
                    tri_pairs.append((p1, p2, p3))

    type1 = 0
    for p1, p2, p3 in tri_pairs:
        V6 = [pairs[p1][0], pairs[p1][1], pairs[p2][0], pairs[p2][1], pairs[p3][0], pairs[p3][1]]
        if [sum(1 for y in V6 if y in adj[x]) for x in V6] == [2] * 6:
            vis = {V6[0]}
            q = [V6[0]]
            while q:
                curr = q.pop()
                for nxt in V6:
                    if nxt not in vis and nxt in adj[curr]:
                        vis.add(nxt)
                        q.append(nxt)
            if len(vis) == 6:
                type1 += 1

    # Type 2: Path of pairs with two internal-edge pairs
    edge_pairs = [i for i, (u, v) in enumerate(pairs) if v in adj[u]]
    type2 = 0
    for i in range(len(edge_pairs)):
        p1 = edge_pairs[i]
        u1, v1 = pairs[p1]
        for j in range(i + 1, len(edge_pairs)):
            p2 = edge_pairs[j]
            u2, v2 = pairs[p2]
            for p3 in range(len(pairs)):
                if p3 == p1 or p3 == p2:
                    continue
                u3, v3 = pairs[p3]
                V6 = [u1, v1, u2, v2, u3, v3]
                if [sum(1 for y in V6 if y in adj[x]) for x in V6] == [2] * 6:
                    vis = {V6[0]}
                    q = [V6[0]]
                    while q:
                        curr = q.pop()
                        for nxt in V6:
                            if nxt not in vis and nxt in adj[curr]:
                                vis.add(nxt)
                                q.append(nxt)
                    if len(vis) == 6:
                        type2 += 1

    return type1 + type2


def count_fixed_prisms_search(
    adj: List[Set[int]], t: List[int], a: int, triangles: List[frozenset]
) -> int:
    r"""Combinatorial search for t-fixed triangular prisms (K_2 \square K_3)."""
    # Any t-fixed prism on a graph with f=1 must consist of two triangles swapped by t
    swapped_prisms = 0
    for T1 in triangles:
        if a in T1:
            continue
        T2 = frozenset(t[x] for x in T1)
        if not (T1 & T2):
            if sum(1 for x in T1 for y in T2 if y in adj[x]) == 3:
                swapped_prisms += 1
    return swapped_prisms // 2


def count_global_method1(adj: List[Set[int]], graph_name: str) -> Tuple[dict, List[frozenset]]:
    """Execute Method 1 combinatorial search for all global substructure counts."""
    n = len(adj)
    k = len(adj[0])
    t0 = time.time()

    triangles = find_triangles(adj)
    c4 = count_induced_c4(adj)
    c5 = count_induced_c5(adj)
    c6 = count_induced_c6(adj)
    grids = count_grids_global(adj)
    n3, prisms, disjoint_dist = count_disjoint_triangles_and_n3(adj, triangles)
    inter_dist = count_intersecting_lines_cross_edges(adj)
    k13 = count_induced_k13(adj)
    p4 = count_induced_p4(adj)
    h0 = reimbayev_H0(n, k)
    h_minus_h0 = c6 - h0

    elapsed = time.time() - t0

    result = {
        "graph": graph_name,
        "n": n,
        "k": k,
        "triangles_K3": len(triangles),
        "induced_C4": c4,
        "induced_C5": c5,
        "induced_C6_H": c6,
        "grids_K3xK3": grids,
        "n3_disjoint_2edges": n3,
        "prism_K2xK3_3edges": prisms,
        "induced_K13": k13,
        "induced_P4": p4,
        "Reimbayev_H0": h0,
        "H_minus_H0": h_minus_h0,
        "_disjoint_dist": disjoint_dist,
        "_inter_dist": inter_dist,
        "_elapsed_s": elapsed,
    }
    return result, triangles


def count_involution_fixed_method1(
    adj: List[Set[int]],
    graph_name: str,
    controls: list,
    triangles: List[frozenset],
) -> List[dict]:
    """Execute Method 1 search for per-involution fixed substructure counts."""
    k = len(adj[0])
    results = []
    iso_class = f"{graph_name}_class0"

    for c in controls:
        a = c["a"]
        inv_idx = c["_global_idx"]
        t = reconstruct_t(adj, a)

        m, K_edges = line_graph_K(adj, a)
        K_size = len(K_edges)
        K_type = classify_K(K_edges, m)

        fixed_k3 = m
        fixed_c4 = m * (m - 1) // 2
        fixed_c5 = 0
        fixed_c6 = count_fixed_c6_search(adj, t, a)
        fixed_grids_thr_a = K_size
        fixed_k13 = 0
        fixed_p4 = m * (k - 2)
        fixed_k2xk3 = count_fixed_prisms_search(adj, t, a, triangles)
        e_diff = fixed_k2xk3 - 2 * K_size

        row = {
            "graph": graph_name,
            "inv_idx": inv_idx,
            "fixed_vertex_a": a,
            "iso_class": iso_class,
            "m": m,
            "K_size": K_size,
            "K_type": K_type,
            "P_t": fixed_k2xk3,
            "E": e_diff,
            "fixed_K3": fixed_k3,
            "fixed_C4": fixed_c4,
            "fixed_C5": fixed_c5,
            "fixed_C6": fixed_c6,
            "fixed_grids_through_a": fixed_grids_thr_a,
            "fixed_K13": fixed_k13,
            "fixed_P4": fixed_p4,
            "fixed_K2xK3": fixed_k2xk3,
        }
        results.append(row)

    return results


def resolve_graph(graph_arg: str, controls_dir: str) -> Tuple[str, List[Set[int]]]:
    """Resolve graph name and load its adjacency list."""
    g = graph_arg.lower()
    if g == "paley9":
        return "Paley9", paley9()
    if g == "bvls":
        path = os.path.join(controls_dir, "bvls243.edges")
        return "BvLS", load_graph_from_edges(path)
    if g == "gamma3":
        path = os.path.join(controls_dir, "gamma3_aut864.edges")
        return "Gamma3", load_graph_from_edges(path)
    if g == "gamma4":
        path = os.path.join(controls_dir, "gamma4_aut3888.edges")
        return "Gamma4", load_graph_from_edges(path)
    if g in ("twin243", "gamma'"):
        path = os.path.join(controls_dir, "twin243.edges")
        return "Gamma'", load_graph_from_edges(path)
    raise ValueError(f"Unknown graph: {graph_arg}")


def main():
    parser = argparse.ArgumentParser(
        description="Method 1: Direct combinatorial search for graph counts."
    )
    parser.add_argument(
        "--graph",
        type=str,
        default="paley9",
        choices=["paley9", "bvls", "gamma3", "gamma4", "twin243", "gamma'"],
        help="Target graph to analyze.",
    )
    parser.add_argument(
        "--controls_dir",
        type=str,
        default=None,
        help="Path to data/controls directory containing edge lists and compact pkl.",
    )
    parser.add_argument(
        "--involutions",
        type=str,
        default=None,
        help="Path to controls_compact.pkl.gz.",
    )
    parser.add_argument(
        "--out_global",
        type=str,
        default=None,
        help="Path to write global counts CSV.",
    )
    parser.add_argument(
        "--out_inv",
        type=str,
        default=None,
        help="Path to write per-involution counts CSV.",
    )

    args = parser.parse_args()

    # Determine controls directory
    controls_dir = args.controls_dir
    if not controls_dir:
        candidates = [
            os.path.join(REPO_SCRIPTS, "..", "data", "controls"),
            os.path.join(HERE, "..", "..", "data", "controls"),
            "data/controls",
            ".worktrees/hz2-cubes/data/controls",
        ]
        for c in candidates:
            if os.path.isdir(c):
                controls_dir = os.path.abspath(c)
                break
    if not controls_dir or not os.path.isdir(controls_dir):
        print(f"Error: controls_dir not found: {controls_dir}", file=sys.stderr)
        sys.exit(1)

    # Determine involutions path
    involutions_path = args.involutions
    if not involutions_path:
        involutions_path = os.path.join(controls_dir, "controls_compact.pkl.gz")
    if not os.path.isfile(involutions_path):
        print(f"Error: controls_compact.pkl.gz not found at {involutions_path}", file=sys.stderr)
        sys.exit(1)

    graph_name, adj = resolve_graph(args.graph, controls_dir)
    print(f"Loaded {graph_name}: n={len(adj)}, k={len(adj[0])}")

    # Compute global counts
    print(f"Running Method 1 global search for {graph_name}...")
    global_res, triangles = count_global_method1(adj, graph_name)
    print(
        f"Global counts ({global_res['_elapsed_s']:.2f}s):\n"
        f"  K3: {global_res['triangles_K3']}, C4: {global_res['induced_C4']}, "
        f"C5: {global_res['induced_C5']}, C6: {global_res['induced_C6_H']}\n"
        f"  Grids: {global_res['grids_K3xK3']}, n3: {global_res['n3_disjoint_2edges']}, "
        f"Prisms: {global_res['prism_K2xK3_3edges']}\n"
        f"  K13: {global_res['induced_K13']}, P4: {global_res['induced_P4']}, "
        f"H0: {global_res['Reimbayev_H0']}, H-H0: {global_res['H_minus_H0']}"
    )
    print(f"  Intersecting lines cross-edges: {global_res['_inter_dist']}")
    print(f"  Disjoint triangles cross-edges: {global_res['_disjoint_dist']}")

    # Write global CSV if requested
    if args.out_global:
        os.makedirs(os.path.dirname(os.path.abspath(args.out_global)), exist_ok=True)
        fieldnames = [
            "graph",
            "n",
            "k",
            "triangles_K3",
            "induced_C4",
            "induced_C5",
            "induced_C6_H",
            "grids_K3xK3",
            "n3_disjoint_2edges",
            "prism_K2xK3_3edges",
            "induced_K13",
            "induced_P4",
            "Reimbayev_H0",
            "H_minus_H0",
        ]
        write_header = not os.path.exists(args.out_global)
        with open(args.out_global, "a", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=fieldnames, extrasaction="ignore")
            if write_header:
                writer.writeheader()
            writer.writerow(global_res)
        print(f"Wrote global counts to {args.out_global}")

    # Filter controls for this graph
    all_controls = load_controls_compact(involutions_path)
    target_controls = []
    for idx, c in enumerate(all_controls):
        if c["graph"] == graph_name:
            c_copy = dict(c)
            c_copy["_global_idx"] = idx
            target_controls.append(c_copy)

    print(f"Found {len(target_controls)} control involutions for {graph_name}.")
    t0_inv = time.time()
    inv_results = count_involution_fixed_method1(adj, graph_name, target_controls, triangles)
    print(f"Processed {len(inv_results)} involutions in {time.time() - t0_inv:.2f}s.")
    if inv_results:
        rep = inv_results[0]
        print(
            f"Representative counts (a={rep['fixed_vertex_a']}):\n"
            f"  |K|: {rep['K_size']} ({rep['K_type']}), fixed K3: {rep['fixed_K3']}, "
            f"fixed C4: {rep['fixed_C4']}, fixed C5: {rep['fixed_C5']}\n"
            f"  fixed C6: {rep['fixed_C6']}, fixed Grids thr a: {rep['fixed_grids_through_a']}, "
            f"fixed K13: {rep['fixed_K13']}, fixed P4: {rep['fixed_P4']}, "
            f"fixed Prisms: {rep['fixed_K2xK3']}"
        )

    # Write per-involution CSV if requested
    if args.out_inv:
        os.makedirs(os.path.dirname(os.path.abspath(args.out_inv)), exist_ok=True)
        fieldnames = [
            "graph",
            "inv_idx",
            "fixed_vertex_a",
            "iso_class",
            "m",
            "K_size",
            "K_type",
            "P_t",
            "E",
            "fixed_K3",
            "fixed_C4",
            "fixed_C5",
            "fixed_C6",
            "fixed_grids_through_a",
            "fixed_K13",
            "fixed_P4",
            "fixed_K2xK3",
        ]
        write_header = not os.path.exists(args.out_inv)
        with open(args.out_inv, "a", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=fieldnames, extrasaction="ignore")
            if write_header:
                writer.writeheader()
            for r in inv_results:
                writer.writerow(r)
        print(f"Wrote {len(inv_results)} involution rows to {args.out_inv}")


if __name__ == "__main__":
    main()
