#!/usr/bin/env python3
"""Plain-Python CNF encoder for the C3b design form of one star.

Spec: h1_cnf (H1, coder)
Target: m in {7, 11}.
"""
import argparse
import hashlib
import json
import os
import sys
from typing import Any, Dict, List, Optional, Tuple, Union

import numpy as np

# Import formulas_perm from scripts/z2_isolated_line/phi_search.py without copying it.
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "../..")))
from scripts.z2_isolated_line.phi_search import formulas_perm


def perm_general(f: Any, n: int) -> np.ndarray:
    M = np.zeros((n, n), dtype=np.int64)
    M[np.arange(n), np.asarray(f, dtype=np.int64)] = 1
    return M


def formulas_general(mu: Any, nu: Any, n: int) -> Tuple[np.ndarray, np.ndarray]:
    """Matrix formula for R and N for general n."""
    mu = np.asarray(mu, dtype=np.int64)
    nu = np.asarray(nu, dtype=np.int64)
    tau = np.arange(n, dtype=np.int64) ^ 1
    J2 = 2 * np.ones((n, n), dtype=np.int64)
    R = (
        J2
        - np.eye(n, dtype=np.int64)
        - perm_general(tau, n)
        - perm_general(mu, n)
        - perm_general(nu[tau], n)
    )
    N = (
        J2
        - perm_general(nu, n)
        - perm_general(tau, n)
        - perm_general(nu[mu], n)
        - perm_general(mu[nu], n)
    )
    return R, N


def get_canonical_W(n: int) -> Tuple[List[Tuple[int, int]], List[int]]:
    """Returns canonical W and tau involution.

    W = [(i, j) for i in range(n) for j in range(i+1, n) if j != i ^ 1], in exactly this order.
    tau(w) is the index in W of the sorted pair (i^1, j^1).
    """
    W = [(i, j) for i in range(n) for j in range(i + 1, n) if j != i ^ 1]
    W_map = {pair: idx for idx, pair in enumerate(W)}
    tau = [0] * len(W)
    for idx, (i, j) in enumerate(W):
        ti, tj = sorted((i ^ 1, j ^ 1))
        tau[idx] = W_map[(ti, tj)]
    return W, tau


def _add_cardinality_equals(
    lits: List[int], target: int, nvars_start: int, clauses: List[List[int]]
) -> Tuple[int, Dict[Tuple[int, int], int]]:
    """Encodes sum(lits) == target with an exact sequential counter.

    Returns (new_nvars, reg_map).
    reg_map maps (i, j) -> variable ID.
    """
    K = len(lits)
    d = target
    nvars = nvars_start
    reg: Dict[Tuple[int, int], int] = {}

    if d < 0 or d > K:
        clauses.append([])
        return nvars, reg

    if d == 0:
        for l in lits:
            clauses.append([-l])
        return nvars, reg

    if d == K:
        for l in lits:
            clauses.append([l])
        return nvars, reg

    # Allocate counter registers s_{i, j} representing prefix_sum(inputs[:i+1]) >= j
    for i in range(K):
        for j in range(1, d + 1):
            if j <= i + 1:
                nvars += 1
                reg[(i, j)] = nvars

    # Definition clauses
    for i in range(K):
        x = lits[i]
        for j in range(1, d + 1):
            if j > i + 1:
                continue
            s = reg[(i, j)]
            has_A = i > 0 and j <= i
            A = reg.get((i - 1, j)) if has_A else None
            is_B_true = j == 1
            has_B = j > 1 and j - 1 <= i
            B = reg.get((i - 1, j - 1)) if has_B else None

            # Forward implications:
            # 1. A -> s  =>  ~A \/ s
            if has_A:
                clauses.append([-A, s])
            # 2. x /\ B -> s  =>  ~x \/ ~B \/ s
            if is_B_true:
                clauses.append([-x, s])
            elif has_B:
                clauses.append([-x, -B, s])

            # Backward implications:
            # 3. s -> A \/ x  =>  ~s \/ A \/ x
            c3 = [-s, x]
            if has_A:
                c3.append(A)
            clauses.append(c3)
            # 4. s -> A \/ B  =>  ~s \/ A \/ B
            if not is_B_true:
                c4 = [-s]
                if has_A:
                    c4.append(A)
                if has_B:
                    c4.append(B)
                clauses.append(c4)

        # Overflow clause: if sum already reached d, subsequent input x cannot be true
        if i >= d:
            prev_d = reg[(i - 1, d)]
            clauses.append([-prev_d, -x])

    # Final equality enforcement: s_{K-1, d} must be true
    clauses.append([reg[(K - 1, d)]])
    return nvars, reg


def build(
    m: int,
    mu: Any,
    nu: Any,
    R: Optional[Any] = None,
    N: Optional[Any] = None,
    D2_overrides: Optional[Dict[Tuple[int, int], int]] = None,
) -> Tuple[int, List[List[int]], List[Tuple[int, int, str]]]:
    """Builds the CNF for the C3b design form of one star.

    Returns (nvars, clauses, segments).
    Every clause belongs to exactly one segment [first_clause, last_clause, label] (1-based).
    """
    n = 2 * m - 2
    mu = list(mu)
    nu = list(nu)

    if R is None or N is None:
        if m == 7:
            R_calc, N_calc = formulas_perm(mu, nu)
        else:
            R_calc, N_calc = formulas_general(mu, nu, n)
        if R is None:
            R = R_calc
        if N is None:
            N = N_calc

    R = np.asarray(R, dtype=np.int64)
    N = np.asarray(N, dtype=np.int64)

    W, tau = get_canonical_W(n)
    num_W = len(W)

    # Base page variables: 1 + x * num_W + w, for x in 0..n-1, w in 0..num_W-1
    def page_var(x: int, w: int) -> int:
        return 1 + x * num_W + w

    nvars = n * num_W
    clauses: List[List[int]] = []
    segments: List[Tuple[int, int, str]] = []

    def start_segment() -> int:
        return len(clauses)

    def end_segment(start_idx: int, label: str) -> None:
        if len(clauses) > start_idx:
            # 1-based clause indexing
            segments.append([start_idx + 1, len(clauses), label])

    # D1: for each w, sum_x h[x][w] = 2
    for w in range(num_W):
        s_idx = start_segment()
        lits = [page_var(x, w) for x in range(n)]
        nvars, _ = _add_cardinality_equals(lits, 2, nvars, clauses)
        end_segment(s_idx, f"D1 w={w}")

    # D2: for each x < y, sum_w h[x][w] * h[y][w] = 1 - [y == mu[x]]
    # When RHS is 0, use binary clauses (~h[x][w] \/ ~h[y][w]) and no product bits.
    for x in range(n):
        for y in range(x + 1, n):
            s_idx = start_segment()
            if D2_overrides is not None and (x, y) in D2_overrides:
                k = D2_overrides[(x, y)]
            elif D2_overrides is not None and (y, x) in D2_overrides:
                k = D2_overrides[(y, x)]
            else:
                k = 1 - (1 if y == mu[x] else 0)
            if k == 0:
                for w in range(num_W):
                    clauses.append([-page_var(x, w), -page_var(y, w)])
            else:
                prod_lits: List[int] = []
                for w in range(num_W):
                    nvars += 1
                    g = nvars
                    prod_lits.append(g)
                    a = page_var(x, w)
                    b = page_var(y, w)
                    # g <-> a /\ b
                    clauses.append([-a, -b, g])
                    clauses.append([-g, a])
                    clauses.append([-g, b])
                nvars, _ = _add_cardinality_equals(prod_lits, k, nvars, clauses)
            end_segment(s_idx, f"D2 x={x} y={y}")

    # D3: for each x and z, sum_{w in W, z in w} h[x][w] = R[z][x]
    for x in range(n):
        for z in range(n):
            s_idx = start_segment()
            target = int(R[z, x])
            lits = [page_var(x, w) for w in range(num_W) if z in W[w]]
            nvars, _ = _add_cardinality_equals(lits, target, nvars, clauses)
            end_segment(s_idx, f"D3 x={x} z={z}")

    # D4: for each ordered pair (x, z), including x = z,
    # sum_w h[x][w] * h[z][tau(w)] = N[x][z]
    # When N[x][z] == 0, use binary clauses and no product bits (confirmed by coordinator).
    for x in range(n):
        for z in range(n):
            s_idx = start_segment()
            target = int(N[x, z])
            if target == 0:
                for w in range(num_W):
                    clauses.append([-page_var(x, w), -page_var(z, tau[w])])
            else:
                prod_lits = []
                for w in range(num_W):
                    nvars += 1
                    g = nvars
                    prod_lits.append(g)
                    a = page_var(x, w)
                    b = page_var(z, tau[w])
                    clauses.append([-a, -b, g])
                    clauses.append([-g, a])
                    clauses.append([-g, b])
                nvars, _ = _add_cardinality_equals(prod_lits, target, nvars, clauses)
            end_segment(s_idx, f"D4 x={x} z={z}")

    return nvars, clauses, segments


def normalize_page_bits(page_bits: Any, n: int, num_W: int) -> List[List[bool]]:
    """Converts various page bit representations to an n x num_W boolean grid."""
    if isinstance(page_bits, (np.ndarray, list)):
        if len(page_bits) == n and isinstance(page_bits[0], (list, np.ndarray, set)):
            # Check if it is a list of bools/ints of length num_W, or a list of w indices
            if len(page_bits[0]) == num_W and not isinstance(page_bits[0], set):
                return [[bool(page_bits[x][w]) for w in range(num_W)] for x in range(n)]
            else:
                # Set/list of w indices for each page x
                pages_set = [set(page_bits[x]) for x in range(n)]
                return [[(w in pages_set[x]) for w in range(num_W)] for x in range(n)]
        elif len(page_bits) == n * num_W:
            return [[bool(page_bits[x * num_W + w]) for w in range(num_W)] for x in range(n)]
        elif len(page_bits) == n * num_W + 1:
            return [[bool(page_bits[1 + x * num_W + w]) for w in range(num_W)] for x in range(n)]

    raise ValueError(f"Unrecognized page_bits format of length {len(page_bits)}")


def aux_assignment(
    m: int,
    mu: Any,
    nu: Any,
    page_bits: Any,
    R: Optional[Any] = None,
    N: Optional[Any] = None,
    D2_overrides: Optional[Dict[Tuple[int, int], int]] = None,
) -> List[bool]:
    """Computes full canonical assignment for all variables given page_bits.

    Returns a list of bools indexed by variable ID (length nvars + 1).
    """
    n = 2 * m - 2
    mu = list(mu)
    nu = list(nu)

    if R is None or N is None:
        if m == 7:
            R_calc, N_calc = formulas_perm(mu, nu)
        else:
            R_calc, N_calc = formulas_general(mu, nu, n)
        if R is None:
            R = R_calc
        if N is None:
            N = N_calc

    R = np.asarray(R, dtype=np.int64)
    N = np.asarray(N, dtype=np.int64)

    W, tau = get_canonical_W(n)
    num_W = len(W)

    H = normalize_page_bits(page_bits, n, num_W)

    # First get total nvars
    nvars, _, _ = build(m, mu, nu, R=R, N=N, D2_overrides=D2_overrides)
    assign = [False] * (nvars + 1)

    # Base page variables
    for x in range(n):
        for w in range(num_W):
            assign[1 + x * num_W + w] = H[x][w]

    var_idx = n * num_W

    # D1
    for w in range(num_W):
        cnt = 0
        for x in range(n):
            if H[x][w]:
                cnt += 1
            for j in range(1, 2 + 1):
                if j <= x + 1:
                    var_idx += 1
                    assign[var_idx] = bool(cnt >= j)

    # D2
    for x in range(n):
        for y in range(x + 1, n):
            if D2_overrides is not None and (x, y) in D2_overrides:
                k = D2_overrides[(x, y)]
            elif D2_overrides is not None and (y, x) in D2_overrides:
                k = D2_overrides[(y, x)]
            else:
                k = 1 - (1 if y == mu[x] else 0)
            if k == 0:
                continue
            prods = []
            for w in range(num_W):
                var_idx += 1
                val = bool(H[x][w] and H[y][w])
                assign[var_idx] = val
                prods.append(val)

            cnt = 0
            for i in range(num_W):
                if prods[i]:
                    cnt += 1
                for j in range(1, k + 1):
                    if j <= i + 1:
                        var_idx += 1
                        assign[var_idx] = bool(cnt >= j)

    # D3
    for x in range(n):
        for z in range(n):
            target = int(R[z, x])
            inps = [H[x][w] for w in range(num_W) if z in W[w]]
            if target <= 0 or target >= len(inps):
                continue
            cnt = 0
            for i in range(len(inps)):
                if inps[i]:
                    cnt += 1
                for j in range(1, target + 1):
                    if j <= i + 1:
                        var_idx += 1
                        assign[var_idx] = bool(cnt >= j)

    # D4
    for x in range(n):
        for z in range(n):
            target = int(N[x, z])
            if target == 0:
                continue
            prods = []
            for w in range(num_W):
                var_idx += 1
                val = bool(H[x][w] and H[z][tau[w]])
                assign[var_idx] = val
                prods.append(val)

            if target < num_W:
                cnt = 0
                for i in range(num_W):
                    if prods[i]:
                        cnt += 1
                    for j in range(1, target + 1):
                        if j <= i + 1:
                            var_idx += 1
                            assign[var_idx] = bool(cnt >= j)

    assert var_idx == nvars, f"Variable count mismatch: allocated {var_idx} vs built {nvars}"
    return assign


def write_dimacs(path: str, nvars: int, clauses: List[List[int]]) -> None:
    """Writes clauses to DIMACS CNF format."""
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open(path, "w") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(str(lit) for lit in cl) + " 0\n")


def compute_sha256(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description="C3b design-form CNF builder")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--class-id", type=int, help="Class ID from kempty_classes.json (m=7)")
    group.add_argument("--star", type=str, help="Path to JSON file containing {'m': ..., 'mu': [...], 'nu': [...]}")

    parser.add_argument("--classes-file", type=str,
                        default=os.path.expanduser("~/conway_scratch/isolated_line_20261104/kempty_classes.json"),
                        help="Path to kempty_classes.json")
    parser.add_argument("--out", type=str, required=True, help="Output CNF path")
    parser.add_argument("--map", type=str, required=True, help="Output map JSON path")

    args = parser.parse_args()

    if args.class_id is not None:
        with open(args.classes_file, "r") as f:
            classes = json.load(f)
        c = classes[args.class_id]
        m = 7
        mu = c["mu"]
        nu = c["nu"]
    else:
        with open(args.star, "r") as f:
            star_data = json.load(f)
        m = star_data["m"]
        mu = star_data["mu"]
        nu = star_data["nu"]

    n = 2 * m - 2
    W, _ = get_canonical_W(n)
    nvars, clauses, segments = build(m, mu, nu)

    write_dimacs(args.out, nvars, clauses)
    cnf_sha = compute_sha256(args.out)

    map_data = {
        "m": m,
        "n": n,
        "W": W,
        "nvars": nvars,
        "nclauses": len(clauses),
        "segments": segments,
        "sha256": cnf_sha,
    }
    os.makedirs(os.path.dirname(os.path.abspath(args.map)), exist_ok=True)
    with open(args.map, "w") as f:
        json.dump(map_data, f, indent=2)

    print(f"Built CNF: {args.out} ({nvars} vars, {len(clauses)} clauses, sha256={cnf_sha[:16]}...)")
    print(f"Map written: {args.map}")


if __name__ == "__main__":
    main()
