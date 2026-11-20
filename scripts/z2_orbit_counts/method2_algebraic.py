"""Method 2: Independent Algebraic / Matrix / Closed-Form Graphlet and Involution Counting.

Computes global counts and per-involution fixed counts on positive control graphs
(Paley(9), BvLS(243), Gamma3, Gamma4, Gamma'/twin243) using integer matrix powers,
traces, triangle-triangle intersection matrices, quotient decomposition, and closed-form theorems.

Standardized CLI and CSV schemas strictly match Method 1.
"""

import argparse
from collections import Counter
import csv
import math
import os
import sys
import time
from typing import Dict, List, Set, Tuple

import numpy as np

# Support running directly or as module
HERE = os.path.dirname(os.path.abspath(__file__))
REPO_SCRIPTS = os.path.dirname(HERE)
if REPO_SCRIPTS not in sys.path:
    sys.path.insert(0, REPO_SCRIPTS)

from z2_orbit_counts.common import (  # noqa: E402
    classify_K,
    line_graph_K,
    load_controls_compact,
    load_graph_from_edges,
    paley9,
    reconstruct_t,
    reimbayev_H0,
)


def build_adjacency_matrix(adj: List[Set[int]]) -> np.ndarray:
    """Build binary adjacency matrix A as integer numpy array."""
    n = len(adj)
    A = np.zeros((n, n), dtype=np.int64)
    for u in range(n):
        for v in adj[u]:
            A[u, v] = 1
    return A


def find_triangles_algebraic(adj: List[Set[int]]) -> List[Tuple[int, int, int]]:
    """Enumerate canonical triangles (u, v, w) with u < v < w."""
    n = len(adj)
    triangles = []
    for u in range(n):
        for v in adj[u]:
            if v > u:
                for w in adj[u] & adj[v]:
                    if w > v:
                        triangles.append((u, v, w))
    return triangles


def build_triangle_incidence_matrix(
    triangles: List[Tuple[int, int, int]], n: int
) -> np.ndarray:
    """Build N_T x n binary triangle-vertex incidence matrix T."""
    Nt = len(triangles)
    T = np.zeros((Nt, n), dtype=np.int64)
    for i, (u, v, w) in enumerate(triangles):
        T[i, u] = 1
        T[i, v] = 1
        T[i, w] = 1
    return T


def count_global_method2(
    adj: List[Set[int]], graph_name: str
) -> Tuple[dict, List[Tuple[int, int, int]], np.ndarray, np.ndarray]:
    """Execute Method 2 algebraic calculation for all global substructure counts."""
    t0 = time.time()
    n = len(adj)
    k = len(adj[0])
    m = k // 2

    # 1. Adjacency matrix & powers
    A = build_adjacency_matrix(adj)
    A2 = A @ A
    A3 = A2 @ A
    tr_A3 = int(np.trace(A3))

    # Triangles: tr(A^3) // 6
    triangles_K3 = tr_A3 // 6
    triangles = find_triangles_algebraic(adj)
    assert len(triangles) == triangles_K3, f"Mismatch in triangle count: {len(triangles)} vs {triangles_K3}"

    # 2. Induced C4: (1/8) 1^T [ A_bar * A^2 * (A^2 - 1) ] 1 == (1/4) n (n - 1 - k)
    A_bar = 1 - np.eye(n, dtype=np.int64) - A
    # Compute via matrix formula:
    c4_mat = int(np.sum(A_bar * A2 * (A2 - 1))) // 8
    c4_formula = n * (n - 1 - k) // 4
    assert c4_mat == c4_formula, f"C4 matrix ({c4_mat}) != formula ({c4_formula})"
    induced_c4 = c4_formula

    # 3. Induced C5: n * k * (k - 2) * (k - 4) // 5 for srg(n, k, 1, 2)
    induced_c5 = n * k * (k - 2) * (k - 4) // 5

    # 4. Induced K_1,3 claw: 8 * n * binom(m, 3)
    induced_k13 = 8 * n * math.comb(m, 3)

    # 5. Induced P4: n * [ k * (k - 2)^2 // 2 - (n - 1 - k) ]
    induced_p4 = n * (k * (k - 2) ** 2 // 2 - (n - 1 - k))

    # 6. Reimbayev baseline H0
    h0 = reimbayev_H0(n, k)

    # 7. Triangle-triangle intersection matrix T A T^T for n3 and prisms
    T = build_triangle_incidence_matrix(triangles, n)
    # Overlap (T T^T)_{ij} = |triangle i \cap triangle j|
    overlap = T @ T.T
    # Cross edges M_{ij} = sum_{u in tri_i, v in tri_j} A_{uv}
    M = T @ A @ T.T

    # Pairs of disjoint triangles: overlap == 0
    Nt = len(triangles)
    disjoint_mask = overlap == 0
    iu = np.triu_indices(Nt, k=1)
    disjoint_iu = disjoint_mask[iu]
    cross_disjoint = M[iu][disjoint_iu]

    counts = Counter(int(x) for x in cross_disjoint)
    disjoint_dist = dict(sorted(counts.items()))

    # n3: disjoint pairs with exactly 2 cross-edges
    n3 = int(counts.get(2, 0))
    # Prisms: disjoint pairs with exactly 3 cross-edges
    prisms = int(counts.get(3, 0))

    # Reimbayev exact identity: H = H0 + n3
    c6_H = h0 + n3
    h_minus_h0 = n3

    # Intersecting lines cross-edges: overlap == 1
    # Each shared vertex has 2 edges into each triangle (4 incident edges in M), so subtract 4
    inter_mask = overlap == 1
    inter_iu = inter_mask[iu]
    cross_inter = M[iu][inter_iu] - 4
    inter_counts = Counter(int(x) for x in cross_inter)
    inter_dist = dict(sorted(inter_counts.items()))

    # 8. Grids (K3 \square K3): (1/9) sum_{a in V} |E(K(a))|
    total_k_edges = sum(len(line_graph_K(adj, a)[1]) for a in range(n))
    assert total_k_edges % 9 == 0, f"Total K edges ({total_k_edges}) not divisible by 9"
    grids = total_k_edges // 9

    elapsed = time.time() - t0

    result = {
        "graph": graph_name,
        "n": n,
        "k": k,
        "triangles_K3": triangles_K3,
        "induced_C4": induced_c4,
        "induced_C5": induced_c5,
        "induced_C6_H": c6_H,
        "grids_K3xK3": grids,
        "n3_disjoint_2edges": n3,
        "prism_K2xK3_3edges": prisms,
        "induced_K13": induced_k13,
        "induced_P4": induced_p4,
        "Reimbayev_H0": h0,
        "H_minus_H0": h_minus_h0,
        "_disjoint_dist": disjoint_dist,
        "_inter_dist": inter_dist,
        "_elapsed_s": elapsed,
    }
    return result, triangles, T, M


def count_involution_fixed_method2(
    adj: List[Set[int]],
    graph_name: str,
    controls: list,
    triangles: List[Tuple[int, int, int]],
    M: np.ndarray,
) -> List[dict]:
    """Execute Method 2 algebraic computation for per-involution fixed substructure counts."""
    n = len(adj)
    k = len(adj[0])
    m = k // 2
    Nt = len(triangles)
    tri_to_idx = {frozenset(tri): i for i, tri in enumerate(triangles)}
    iso_class = f"{graph_name}_class0"
    results = []

    for c in controls:
        a = c["a"]
        inv_idx = c["_global_idx"]
        t = reconstruct_t(adj, a)

        # Line graph K through a
        m_k, K_edges = line_graph_K(adj, a)
        assert m_k == m
        K_size = len(K_edges)
        K_type = classify_K(K_edges, m)

        # 1. Fixed K3: m = k // 2
        fixed_k3 = m

        # 2. Fixed C4: binom(m, 2)
        fixed_c4 = m * (m - 1) // 2

        # 3. Fixed C5: strictly 0
        fixed_c5 = 0

        # 4. Fixed grids through a: |E(K(a))|
        fixed_grids_thr_a = K_size

        # 5. Fixed K_1,3: strictly 0
        fixed_k13 = 0

        # 6. Fixed P4: m * (k - 2)
        fixed_p4 = m * (k - 2)

        # 7. Fixed prisms K2 \square K3 via triangle permutation Pi_t and M
        # Action of t on triangles:
        pi_t = [tri_to_idx[frozenset((t[u], t[v], t[w]))] for (u, v, w) in triangles]
        # Sum over triangles i not containing a where M[i, pi_t[i]] == 3
        swapped_prism_count = sum(
            1 for i, tri in enumerate(triangles) if a not in tri and M[i, pi_t[i]] == 3
        )
        assert swapped_prism_count % 2 == 0
        fixed_k2xk3 = swapped_prism_count // 2

        # 8. Fixed C6 via signed quotient matrix powers:
        # Collect far orbits (pairs) of t outside N(a) U {a}
        far_pairs = []
        seen = set()
        for u in range(n):
            if u != a and u not in adj[a] and u not in seen:
                tu = t[u]
                seen.add(u)
                seen.add(tu)
                far_pairs.append((u, tu))

        N_far = len(far_pairs)
        if N_far >= 3:
            Q = np.zeros((N_far, N_far), dtype=np.int64)
            S = np.zeros((N_far, N_far), dtype=np.int64)
            for i in range(N_far):
                ui, vi = far_pairs[i]
                for j in range(i + 1, N_far):
                    uj, vj = far_pairs[j]
                    c1 = uj in adj[ui]
                    c2 = vj in adj[ui]
                    if c1 and not c2:
                        Q[i, j] = Q[j, i] = 1
                        S[i, j] = S[j, i] = 1
                    elif c2 and not c1:
                        Q[i, j] = Q[j, i] = 1
                        S[i, j] = S[j, i] = -1

            tr_Q3 = int(np.trace(Q @ Q @ Q))
            tr_S3 = int(np.trace(S @ S @ S))
            type1 = (tr_Q3 - tr_S3) // 12
        else:
            type1 = 0

        type2 = 2 * (m * (m - 1) // 2)
        fixed_c6 = type1 + type2

        row = {
            "graph": graph_name,
            "inv_idx": inv_idx,
            "fixed_vertex_a": a,
            "iso_class": iso_class,
            "m": m,
            "K_size": K_size,
            "K_type": K_type,
            "P_t": fixed_k2xk3,
            "E": fixed_k2xk3 - 2 * K_size,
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
        description="Method 2: Algebraic / matrix / closed-form graphlet and involution counting."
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

    # Compute global counts via Method 2
    print(f"Running Method 2 algebraic calculations for {graph_name}...")
    global_res, triangles, T, M = count_global_method2(adj, graph_name)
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
    inv_results = count_involution_fixed_method2(adj, graph_name, target_controls, triangles, M)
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
