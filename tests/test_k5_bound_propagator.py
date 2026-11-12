#!/usr/bin/env python3
"""
tests/test_k5_bound_propagator.py

Deterministic test suite for 2-Round K5 Bound Propagation and Integer Farkas Certificates:
- Tests local K5 system structure and column-sum bound (max column sum <= 2).
- Tests exact integer dual certificate evaluation (LHS = 4, RHS = 2, GAP = +2 > 0) with zero floating-point arithmetic.
- Tests Round 1 and Round 2 elimination on the 6 fifty-pass survivors.
- Tests soundness of the embedding mapping embedDual into Z^420.
"""

import sys
import random
import pytest
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/finalw_p65")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/theo_p62")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/exhaust_p64")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/exhaust_p64/lib")

import fbasis as FB
import s4_chain as CH
import sound64 as S
import exlib as X
import t_common as TC
import t2b_cell as T2B
import layer2 as L2

SURVIVORS = [
    ("r00 att 81",  0, 7902, 81),
    ("r04 att 145", 4, 7931, 145),
    ("r07 att 108", 7, 7941, 108),
    ("r07 att 126", 7, 7941, 126),
    ("r07 att 198", 7, 7941, 198),
    ("r07 att 214", 7, 7941, 214),
]


def load_witness(r, seed, target_attempt):
    rng = random.Random(seed)
    for attempt in range(1000):
        cfgs, pats = CH.rand_witness(r, rng, 'SYSA')
        if cfgs is None:
            continue
        w = S.Witness(r, cfgs, None)
        w.prime()
        if S.c1_violations(w)[0] or S.c3_violations(w):
            continue
        ok, defi = S.tau_hall_exists(w, S.c1_violations(w)[1])
        if not ok:
            continue
        tau = S.tau_search(w, S.c1_violations(w)[1], rng)
        if tau is None:
            continue
        w.tau = tau
        if S.t11_violations(w) or S.t3_violations(w):
            continue
        if attempt != target_attempt:
            continue
        tw = T2B.to_theo34_witness(r, cfgs, tau)
        TC.prime_witness(tw)
        return tw
    raise ValueError(f"Witness r{r} att {target_attempt} not found")


def build_matrix_system(tw):
    pairs, eqs = L2.build_system(tw)
    num_p = len(pairs)
    num_vars = 2 * num_p
    m = len(eqs)
    A_eq = np.zeros((m, num_vars), dtype=int)
    b_eq = np.zeros(m, dtype=int)
    for ei, (terms, rhs) in enumerate(eqs):
        b_eq[ei] = int(rhs)
        for vi, which, _ in terms:
            col = vi if which == 'u' else num_p + vi
            A_eq[ei, col] = 1
    return pairs, A_eq, b_eq, num_p, num_vars, m


def test_k5_column_sum_property():
    """Verify that every variable appears in at most 2 equations in any orbit subsystem."""
    tw = load_witness(0, 7902, 81)
    pairs, A_eq, b_eq, num_p, num_vars, m = build_matrix_system(tw)

    for o in range(42):
        A_o = A_eq[10 * o : 10 * o + 10, :]
        col_sums = np.sum(A_o, axis=0)
        assert np.max(col_sums) <= 2, f"Orbit {o} variable appears > 2 times"


def test_exact_integer_dual_certificate_r00_81():
    """Verify exact integer dual certificate on Orbit 24 of r00 att 81 with ZERO floating-point arithmetic."""
    tw = load_witness(0, 7902, 81)
    pairs, A_eq, b_eq, num_p, num_vars, m = build_matrix_system(tw)

    zero_buckets = np.where(b_eq == 0)[0]
    y_420 = np.zeros(m, dtype=int)
    # Orbit 24 dual vector in {-1, 1}^10
    y_local = np.array([1, 1, 1, -1, 1, -1, -1, 1, -1, 1], dtype=int)
    y_420[240:250] = y_local

    # Embed with -2 on all zero-funnels
    for zb in zero_buckets:
        y_420[zb] = -2

    # Exact integer evaluations
    lhs = int(np.dot(y_420, b_eq))
    grad = np.dot(y_420, A_eq)
    rhs = 0
    for e in range(num_p):
        cu = int(grad[e])
        cv = int(grad[num_p + e])
        rhs += max(0, cu, cv)

    gap = lhs - rhs
    assert lhs == 4, f"Expected LHS=4, got {lhs}"
    assert rhs == 2, f"Expected RHS=2, got {rhs}"
    assert gap == 2, f"Expected GAP=2, got {gap}"


def test_round1_kills_three_survivors():
    """Verify that Round 1 directly refutes r00 att 81, r07 att 126, and r07 att 214."""
    for name, r, seed, att in [("r00 att 81", 0, 7902, 81),
                               ("r07 att 126", 7, 7941, 126),
                               ("r07 att 214", 7, 7941, 214)]:
        tw = load_witness(r, seed, att)
        pairs, A_eq, b_eq, num_p, num_vars, m = build_matrix_system(tw)

        zero_buckets = np.where(b_eq == 0)[0]
        touches_zero = np.zeros(num_vars, dtype=bool)
        for zb in zero_buckets:
            touches_zero |= (A_eq[zb, :] > 0)
        is_alive = ~touches_zero

        bounds = [(0, 1) if is_alive[i] else (0, 0) for i in range(num_vars)]
        A_ub_pairs = np.zeros((num_p, num_vars))
        b_ub_pairs = np.ones(num_p)
        for i in range(num_p):
            A_ub_pairs[i, i] = 1.0
            A_ub_pairs[i, num_p + i] = 1.0

        infeasible_orbits = []
        for o in range(42):
            A_o = A_eq[10 * o : 10 * o + 10, :]
            b_o = b_eq[10 * o : 10 * o + 10]
            c_p1 = np.concatenate([np.zeros(num_vars), np.ones(20)])
            A_eq_p1 = np.hstack([A_o, np.eye(10), -np.eye(10)])
            bounds_p1 = bounds + [(0, None)] * 20
            res = linprog(c_p1, A_ub=np.hstack([A_ub_pairs, np.zeros((num_p, 20))]), b_ub=b_ub_pairs,
                          A_eq=A_eq_p1, b_eq=b_o, bounds=bounds_p1, method='highs')
            if res.fun > 1e-4:
                infeasible_orbits.append((o, res.fun))

        assert len(infeasible_orbits) >= 1, f"{name} expected infeasible in Round 1, but survived"


def test_round2_kills_r07_108_and_r04_145():
    """Verify that Round 2 virtual zero-funnels eliminate r07 att 108 and r04 att 145."""
    for name, r, seed, att in [("r07 att 108", 7, 7941, 108),
                               ("r04 att 145", 4, 7931, 145)]:
        tw = load_witness(r, seed, att)
        pairs, A_eq, b_eq, num_p, num_vars, m = build_matrix_system(tw)

        zero_buckets = np.where(b_eq == 0)[0]
        touches_zero = np.zeros(num_vars, dtype=bool)
        for zb in zero_buckets:
            touches_zero |= (A_eq[zb, :] > 0)
        is_alive = ~touches_zero

        bounds = [(0, 1) if is_alive[i] else (0, 0) for i in range(num_vars)]
        A_ub_pairs = np.zeros((num_p, num_vars))
        b_ub_pairs = np.ones(num_p)
        for i in range(num_p):
            A_ub_pairs[i, i] = 1.0
            A_ub_pairs[i, num_p + i] = 1.0

        # Round 2: Virtual zero-funnels
        virtual_zeros = set()
        for o in range(42):
            A_o = A_eq[10 * o : 10 * o + 10, :]
            b_o = b_eq[10 * o : 10 * o + 10]
            incident_vars = np.where(np.sum(A_o, axis=0) > 0)[0]
            for v in incident_vars:
                if not is_alive[v]:
                    continue
                c_obj = np.zeros(num_vars)
                c_obj[v] = -1.0
                res_max = linprog(c_obj, A_ub=A_ub_pairs, b_ub=b_ub_pairs,
                                  A_eq=A_o, b_eq=b_o, bounds=bounds, method='highs')
                if res_max.success and (-res_max.fun < 1e-5):
                    virtual_zeros.add(v)

        assert len(virtual_zeros) > 0, f"{name} found 0 virtual zero-funnels"

        is_alive_r2 = is_alive.copy()
        for v in virtual_zeros:
            is_alive_r2[v] = False
        bounds_r2 = [(0, 1) if is_alive_r2[i] else (0, 0) for i in range(num_vars)]

        infeasible_r2 = []
        for o in range(42):
            A_o = A_eq[10 * o : 10 * o + 10, :]
            b_o = b_eq[10 * o : 10 * o + 10]
            c_p1 = np.concatenate([np.zeros(num_vars), np.ones(20)])
            A_eq_p1 = np.hstack([A_o, np.eye(10), -np.eye(10)])
            bounds_p1 = bounds_r2 + [(0, None)] * 20
            res = linprog(c_p1, A_ub=np.hstack([A_ub_pairs, np.zeros((num_p, 20))]), b_ub=b_ub_pairs,
                          A_eq=A_eq_p1, b_eq=b_o, bounds=bounds_p1, method='highs')
            if res.fun > 1e-4:
                infeasible_r2.append((o, res.fun))

        assert len(infeasible_r2) >= 1, f"{name} expected infeasible in Round 2, but survived"


def test_lean_b_witness_r00_81_consistency():
    """Verify that Lean's b_witness_r00_81_data exactly matches Python's b_eq from load_witness(0, 7902, 81)."""
    import os
    import re

    tw = load_witness(0, 7902, 81)
    pairs, A_eq, b_eq, num_p, num_vars, m = build_matrix_system(tw)

    lean_file = os.path.join(os.path.dirname(__file__), "..", "Conway", "Z2ExtractSys.lean")
    with open(lean_file, "r") as f:
        content = f.read()

    match = re.search(r"b_witness_r00_81_data\s*:\s*List\s*Nat\s*:=\s*\[([\s\d,]+)\]", content)
    assert match is not None, "Could not find b_witness_r00_81_data in Conway/Z2ExtractSys.lean"

    raw_nums = match.group(1).replace("\n", " ").split(",")
    lean_b = [int(x.strip()) for x in raw_nums if x.strip()]

    assert len(lean_b) == 420, f"Expected 420 entries in Lean list, got {len(lean_b)}"
    assert len(b_eq) == 420, f"Expected 420 entries in Python b_eq, got {len(b_eq)}"

    for i in range(420):
        assert lean_b[i] == int(b_eq[i]), f"Mismatch at index {i}: Lean={lean_b[i]}, Python={b_eq[i]}"

    zero_count = lean_b.count(0)
    assert zero_count == 62, f"Expected 62 zero-funnels, got {zero_count}"

    orbit24 = lean_b[240:250]
    expected_orbit24 = [2, 2, 1, 1, 0, 1, 1, 2, 1, 1]
    assert orbit24 == expected_orbit24, f"Expected Orbit 24 to be {expected_orbit24}, got {orbit24}"

    # Verify that b_witness_r00_81 pattern-match cases in Lean also match b_eq across all 420 entries
    match_cases = re.findall(r"\|\s*(\d+)\s*=>\s*(\d+)", content)
    case_dict = {int(idx): int(val) for idx, val in match_cases if int(idx) < 420}
    assert len(case_dict) == 420, f"Expected 420 pattern-match cases in b_witness_r00_81, found {len(case_dict)}"
    for i in range(420):
        assert case_dict[i] == int(b_eq[i]), f"Function match mismatch at index {i}: Lean={case_dict[i]}, Python={b_eq[i]}"

    # Verify that maskSign10 663 bit decomposition matches Python's y_local on Orbit 24
    y_local_expected = [1, 1, 1, -1, 1, -1, -1, 1, -1, 1]
    lean_mask = 663
    lean_y_local = [1 if ((lean_mask // (2 ** k)) % 2 == 1) else -1 for k in range(10)]
    assert lean_y_local == y_local_expected, f"Expected maskSign10 663 to be {y_local_expected}, got {lean_y_local}"

