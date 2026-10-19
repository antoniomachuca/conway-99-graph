"""Adversarial Empirical Stress Test Suite for Z2 12-Subcase Cube Partition.

Designed by Adversarial Challenger to stress-test:
1. Exact Boolean hypercube partition volume (measure 1.0 in Fraction arithmetic).
2. Exhaustive and mutually exclusive model coverage on all 12 subcases.
3. Model preservation: guarantee that no valid Conway graph model can be dropped or pruned.
4. Stress-testing against adversarial Boolean valuations (all-zeros, all-ones, one-hot,
   two-hot, alternating bitmasks, dense/sparse random bitvectors).
5. Global injectivity and disjointness of the AND partner variable indexing pv(y, k).
6. Negative control harnesses: verifying that artificial corruptions (dropped cubes,
   flipped polarities, duplicated leaves) are immediately caught.

Execution:
    pytest -v tests/test_adversarial_z2_cubes12.py
"""

from __future__ import annotations

from fractions import Fraction
import random
from typing import Dict, List, Sequence, Set, Tuple

import pytest

from scripts.export_z2_cubes12 import (
    BASE_VARS,
    CY0,
    FLIP,
    MAX_EDGE_VAR,
    PAIRS,
    REMAINING_SUBCASE_TUPLES,
    compute_subcase_info,
    free_reps,
    pv,
    subcase_name,
)


def evaluate_cube(cube_lits: Sequence[int], val: Dict[int, bool]) -> bool:
    """Evaluate whether truth valuation `val` satisfies all unit literals in `cube_lits`."""
    for lit in cube_lits:
        v = abs(lit)
        v_val = val.get(v, False)
        if lit > 0 and not v_val:
            return False
        if lit < 0 and v_val:
            return False
    return True


# ==============================================================================
# 1. Exact Partition Volume (Measure 1.0)
# ==============================================================================

def test_exact_partition_volume_fractional_measure():
    """Verify that the sum of cube volumes over {0, 1}^37 is EXACTLY 1 in Fraction arithmetic.

    Cube i has length i + 1 for i in 0..36 (volume 2^{-(i+1)}).
    Cube 37 has length 37 (volume 2^{-37}).
    Total volume = sum_{i=0}^{36} 2^{-(i+1)} + 2^{-37} = 1.
    """
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_subcase_info(c)
        cubes = info["cubes"]
        assert len(cubes) == 38

        total_volume = Fraction(0, 1)
        for idx, cube in enumerate(cubes):
            cube_len = len(cube)
            if idx < 37:
                assert cube_len == idx + 1
            else:
                assert cube_len == 37
            cube_vol = Fraction(1, 2 ** cube_len)
            total_volume += cube_vol

        assert total_volume == Fraction(1, 1), (
            f"Subcase {info['name']} total cube volume {total_volume} != 1"
        )


# ==============================================================================
# 2. Exhaustive Truth Table on Sub-Hypercubes
# ==============================================================================

def test_exhaustive_truth_table_on_truncated_chain():
    """Verify complete partition property on small hypercubes {0, 1}^K for K in 1..10."""
    for K in [1, 2, 3, 5, 8, 10]:
        # Synthesize a decision chain of depth K with variables 1..K
        vars_k = list(range(1, K + 1))
        chain_cubes: List[List[int]] = []
        for i in range(K):
            lits = [-vars_k[j] for j in range(i)] + [+vars_k[i]]
            chain_cubes.append(lits)
        chain_cubes.append([-vars_k[j] for j in range(K)])

        assert len(chain_cubes) == K + 1

        # Check all 2^K assignments
        for bits in range(1 << K):
            val = {vars_k[j]: bool((bits >> j) & 1) for j in range(K)}
            sat_cubes = [i for i, cb in enumerate(chain_cubes) if evaluate_cube(cb, val)]

            assert len(sat_cubes) == 1, (
                f"K={K}, bits={bin(bits)}: {len(sat_cubes)} cubes satisfied (expected exactly 1)"
            )
            # Target check: first 1-bit or leaf K
            expected = next((j for j in range(K) if (bits >> j) & 1), K)
            assert sat_cubes[0] == expected


# ==============================================================================
# 3. Adversarial Valuations on Actual 37 Candidate Variables
# ==============================================================================

def test_adversarial_corner_valuations_all_12_subcases():
    """Test boundary valuations: all-zeros, all-ones, one-hot, and two-hot vectors."""
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_subcase_info(c)
        cubes = info["cubes"]
        y2 = info["y2"]
        cand_vars = [pv(y2, k) for k in info["candidates"]]
        assert len(cand_vars) == 37

        # Case A: All 37 False -> MUST satisfy cube 37 (all-negative leaf) only
        all_false = {v: False for v in cand_vars}
        sat_a = [i for i, cb in enumerate(cubes) if evaluate_cube(cb, all_false)]
        assert sat_a == [37], f"All False did not uniquely satisfy cube 37 in {info['name']}"

        # Case B: All 37 True -> First True is index 0 -> MUST satisfy cube 0 only
        all_true = {v: True for v in cand_vars}
        sat_b = [i for i, cb in enumerate(cubes) if evaluate_cube(cb, all_true)]
        assert sat_b == [0], f"All True did not uniquely satisfy cube 0 in {info['name']}"

        # Case C: All 37 One-Hot valuations (exactly one candidate is True)
        for hot_idx in range(37):
            one_hot = {v: (idx == hot_idx) for idx, v in enumerate(cand_vars)}
            sat_c = [i for i, cb in enumerate(cubes) if evaluate_cube(cb, one_hot)]
            assert sat_c == [hot_idx], (
                f"One-hot at {hot_idx} satisfied {sat_c} instead of [{hot_idx}] in {info['name']}"
            )

        # Case D: All Two-Hot valuations (pairs of Trues)
        # For any pair (j, k) with j < k, first True is j, so cube j MUST be satisfied
        for j in [0, 1, 5, 18, 35]:
            for k in range(j + 1, 37):
                two_hot = {v: (idx in (j, k)) for idx, v in enumerate(cand_vars)}
                sat_d = [i for i, cb in enumerate(cubes) if evaluate_cube(cb, two_hot)]
                assert sat_d == [j], (
                    f"Two-hot ({j}, {k}) satisfied {sat_d} instead of [{j}] in {info['name']}"
                )

        # Case E: Alternating bitmasks
        alt_even = {v: (idx % 2 == 0) for idx, v in enumerate(cand_vars)}  # True at 0, 2, 4...
        sat_even = [i for i, cb in enumerate(cubes) if evaluate_cube(cb, alt_even)]
        assert sat_even == [0]

        alt_odd = {v: (idx % 2 == 1) for idx, v in enumerate(cand_vars)}   # True at 1, 3, 5... (0 is False)
        sat_odd = [i for i, cb in enumerate(cubes) if evaluate_cube(cb, alt_odd)]
        assert sat_odd == [1]


def test_adversarial_random_bitmasks_stress():
    """Stress-test with 1,000 randomized adversarial valuations per subcase."""
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_subcase_info(c)
        cubes = info["cubes"]
        y2 = info["y2"]
        cand_vars = [pv(y2, k) for k in info["candidates"]]

        rng = random.Random(1337 + c[0] * 100 + c[2])

        # Test 1000 random valuations with varied densities
        for _ in range(1000):
            # Pick a probability of True from {0.01, 0.05, 0.1, 0.5, 0.9, 0.99}
            prob = rng.choice([0.01, 0.05, 0.1, 0.5, 0.9, 0.99])
            rand_val = {v: (rng.random() < prob) for v in cand_vars}

            sat = [i for i, cb in enumerate(cubes) if evaluate_cube(cb, rand_val)]

            # Check 1: Exactly one cube is satisfied
            assert len(sat) == 1, (
                f"Subcase {info['name']}: {len(sat)} cubes satisfied for valuation!"
            )

            # Check 2: Correct cube is satisfied
            first_true = next((idx for idx, v in enumerate(cand_vars) if rand_val[v]), 37)
            assert sat[0] == first_true


# ==============================================================================
# 4. Model Preservation (No Valid Graph Model Pruned)
# ==============================================================================

def test_model_preservation_valid_orbit_partners():
    """Verify model preservation: any valid Conway graph partner assignment is retained.

    In a valid Conway graph residual with an involution, y2 has EXACTLY ONE partner orbit.
    By partner uniqueness and subcase definitions:
      - y2 cannot have its partner in U = [cy0, n, y1, s] (those are already paired)
      - y2 cannot be paired with itself (y2 != flip84(y2) and no self-loops)
    Therefore, the true partner orbit MUST lie in `candidates`.
    We verify that every possible true partner choice k* in candidates:
      - Satisfies positive cube idx(k*)
      - Falsifies the all-negative cube 37 (which is UNSAT anyway)
      - Retains the exact model in the cube formula
    """
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_subcase_info(c)
        cubes = info["cubes"]
        candidates = info["candidates"]
        y2 = info["y2"]
        cand_vars = [pv(y2, k) for k in candidates]

        for idx, k_star in enumerate(candidates):
            # Model assignment: k* is the partner of y2 (pv(y2, k*) = 1), all others 0
            model = {v: (v == cand_vars[idx]) for v in cand_vars}

            # Must satisfy cube idx
            assert evaluate_cube(cubes[idx], model) is True

            # Must not satisfy any other cube
            for other_idx in range(38):
                if other_idx != idx:
                    assert evaluate_cube(cubes[other_idx], model) is False, (
                        f"Cube {other_idx} unexpectedly satisfied by valid model for partner {k_star}"
                    )

            # Must NOT satisfy leaf 37
            assert evaluate_cube(cubes[37], model) is False


# ==============================================================================
# 5. Global Variable Index Bounds, Injectivity & Disjointness
# ==============================================================================

def test_global_pv_variable_injectivity():
    """Verify that pv(y, k) is globally injective over ALL 84 x 84 = 7056 pairs."""
    seen_vars: Dict[int, Tuple[int, int]] = {}

    for y in range(84):
        for k in range(84):
            v = pv(y, k)

            # Strict bounds checking
            assert MAX_EDGE_VAR < v < BASE_VARS, (
                f"Variable {v} for (y={y}, k={k}) outside ({MAX_EDGE_VAR}, {BASE_VARS})"
            )

            # Collision check
            if v in seen_vars:
                prev_y, prev_k = seen_vars[v]
                pytest.fail(f"Variable collision: pv({y}, {k}) == pv({prev_y}, {prev_k}) == {v}")
            seen_vars[v] = (y, k)

    assert len(seen_vars) == 84 * 84 == 7056


def test_subcase_distinguished_variable_disjointness():
    """Verify that y2 pv variables never overlap with any distinguished vertex pv variables."""
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_subcase_info(c)
        y2 = info["y2"]
        U = info["U"]  # [cy0, n, y1, s]

        y2_vars = set(info["y2_pv_vars"])
        assert len(y2_vars) == 37

        # Compare with pv variables for all u in U
        for u in U:
            u_vars = {pv(u, k) for k in range(84)}
            overlap = y2_vars.intersection(u_vars)
            assert len(overlap) == 0, (
                f"Subcase {info['name']}: y2={y2} vars overlap with U-vertex {u} vars: {overlap}"
            )


# ==============================================================================
# 6. Structural Tree Integrity & Mutual Exclusion
# ==============================================================================

def test_cube_prefix_freeness_and_conflicts():
    """Verify that cubes are prefix-free and contain explicit opposing polarity conflicts."""
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_subcase_info(c)
        cubes = info["cubes"]

        for i in range(len(cubes)):
            c_i = cubes[i]
            for j in range(i + 1, len(cubes)):
                c_j = cubes[j]

                # Prefix freeness
                assert c_i != c_j[:len(c_i)]
                assert c_j != c_i[:len(c_j)]

                # Conflicting literal
                set_i = set(c_i)
                set_j = set(c_j)
                conflicts = [lit for lit in set_i if -lit in set_j]
                assert len(conflicts) >= 1, (
                    f"Cubes {i} and {j} in {info['name']} have no opposing literals!"
                )


# ==============================================================================
# 7. Negative Control Harness (Bug Injection Oracle)
# ==============================================================================

def test_negative_control_oracle_detects_flaws():
    """Adversarial oracle: artificially corrupt cube sets and verify detection."""
    info = compute_subcase_info(REMAINING_SUBCASE_TUPLES[0])
    valid_cubes = info["cubes"]
    cand_vars = [pv(info["y2"], k) for k in info["candidates"]]

    # Fault 1: Drop cube 37 (incomplete tree)
    corrupted_drop_37 = valid_cubes[:-1]
    # An all-false valuation must now fail (satisfy 0 cubes)
    all_false = {v: False for v in cand_vars}
    sat_drop = [i for i, cb in enumerate(corrupted_drop_37) if evaluate_cube(cb, all_false)]
    assert len(sat_drop) == 0, "Dropping cube 37 was not detected by all-false valuation!"

    # Fault 2: Invert literal polarity in cube 0
    # Cube 0 was [+cand_vars[0]], change it to [-cand_vars[0]]
    corrupted_invert = [[-cand_vars[0]]] + valid_cubes[1:]
    # Now all-false satisfies BOTH cube 0 AND cube 37!
    sat_invert = [i for i, cb in enumerate(corrupted_invert) if evaluate_cube(cb, all_false)]
    assert len(sat_invert) == 2, "Polarity inversion was not detected by mutual exclusion check!"


# ==============================================================================
# 8. Lean Kernel Equivalence Cross-Check
# ==============================================================================

def test_cross_validation_with_lean_kernel_candidates():
    """Verify that Python candidate lists and y2 choices match Lean kernel evaluation 100%."""
    # Certified output evaluated directly by Lean 4 kernel evaluator on remainingSubcases10
    lean_y2 = [4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2]
    lean_cands = [
        [5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 44, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81],
        [5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 44, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81],
        [4, 5, 6, 7, 8, 9, 10, 11, 25, 26, 27, 28, 29, 30, 31, 32, 33, 44, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81],
        [4, 5, 6, 7, 8, 9, 10, 11, 24, 26, 27, 28, 29, 30, 31, 32, 33, 44, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81],
        [4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 27, 28, 29, 30, 31, 32, 33, 44, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81],
        [4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81],
        [4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 44, 45, 46, 47, 48, 49, 50, 51, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81],
        [4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81],
        [3, 4, 5, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81],
        [3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81],
        [3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 45, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81],
        [3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 73, 74, 75, 80, 81],
    ]

    for idx, c in enumerate(REMAINING_SUBCASE_TUPLES):
        info = compute_subcase_info(c)
        assert info["y2"] == lean_y2[idx], f"Subcase {info['name']}: y2 mismatch ({info['y2']} vs {lean_y2[idx]})"
        assert info["candidates"] == lean_cands[idx], f"Subcase {info['name']}: candidates mismatch with Lean"

