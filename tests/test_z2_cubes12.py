"""Unit and Property Test Suite for Z2 12-Subcase Cube-and-Conquer Decomposition.

Validates the mathematical specification, variable bounds, cube counts, mutual exclusion,
and exhaustiveness of the 12 surviving hZ2 subcases (456 sub-problems total)
derived from Conway.Z2TwinBridge and Conway.Z2Cubes12.

Execution:
    pytest -v tests/test_z2_cubes12.py
"""

from __future__ import annotations

import random
from typing import Dict, List, Set, Tuple

import pytest

from scripts.export_z2_cubes12 import (
    BASE_VARS,
    CY0,
    FLIP,
    MAX_EDGE_VAR,
    PAIRS,
    REMAINING_SUBCASE_TUPLES,
    case_name,
    compute_subcase_info,
    free_reps,
    pv,
    subcase_name,
)


def test_pairs_and_flip_bijection():
    """Verify that PAIRS has 84 elements and FLIP is a fixed-point-free involution."""
    assert len(PAIRS) == 84
    assert len(FLIP) == 84

    # Every pair is distinct and valid
    assert len(set(PAIRS)) == 84
    for a, b in PAIRS:
        assert 0 <= a < b < 14
        assert a // 2 != b // 2

    # FLIP is an involution with 0 fixed points
    for y in range(84):
        fl = FLIP[y]
        assert fl != y, f"FLIP has a fixed point at y={y}"
        assert FLIP[fl] == y, f"FLIP is not an involution: FLIP[FLIP[{y}]] != {y}"


def test_subcase_count_and_tuples():
    """Verify that REMAINING_SUBCASE_TUPLES matches remainingSubcases10 (length 12)."""
    assert len(REMAINING_SUBCASE_TUPLES) == 12

    # Verify breakdown: 7 from Case 1, 5 from Case 0, 0 from Case 2
    case1_subcases = [c for c in REMAINING_SUBCASE_TUPLES if c[0] == 2]
    case0_subcases = [c for c in REMAINING_SUBCASE_TUPLES if c[0] == 44]
    case2_subcases = [c for c in REMAINING_SUBCASE_TUPLES if c[0] == 1]

    assert len(case1_subcases) == 7
    assert len(case0_subcases) == 5
    assert len(case2_subcases) == 0, "Case 2 (cn2) must be completely eliminated by noTwin"

    # Exact expected tuples from Conway.Z2TwinBridge
    expected_case1_s = {3, 4, 24, 25, 26, 44, 60}
    expected_case0_s = {2, 6, 45, 46, 72}

    assert {s for _, _, s in case1_subcases} == expected_case1_s
    assert {s for _, _, s in case0_subcases} == expected_case0_s

    # All y1 coordinates must be 1 (y1c1 = y1c0 = 1)
    for _, y1, _ in REMAINING_SUBCASE_TUPLES:
        assert y1 == 1


def test_case_names_and_identifiers():
    """Verify subcase naming conventions."""
    assert case_name(2) == "1"
    assert case_name(44) == "0"
    with pytest.raises(ValueError):
        case_name(99)

    names = [subcase_name(c) for c in REMAINING_SUBCASE_TUPLES]
    assert len(set(names)) == 12
    assert "Z2_c1_s3" in names
    assert "Z2_c0_s72" in names


def test_pv_variable_formula_and_range():
    """Verify that pv(y, k) is strictly positive, strictly within [7057, BASE_VARS - 1]."""
    for y in range(84):
        for k in range(84):
            v = pv(y, k)
            assert isinstance(v, int)
            assert v > MAX_EDGE_VAR, f"pv({y}, {k})={v} <= MAX_EDGE_VAR (7056)"
            assert 7057 <= v < BASE_VARS, f"pv({y}, {k})={v} out of range [7057, {BASE_VARS})"

            # Direct formula check: 7057 + 7056 * y + 84 * flip(y) + k
            expected = 7057 + 7056 * y + 84 * FLIP[y] + k
            assert v == expected


def test_free_reps_and_y2_selection():
    """Verify deterministic selection of y2 and 37 candidates for each subcase."""
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_subcase_info(c)
        U = info["U"]
        y2 = info["y2"]
        candidates = info["candidates"]

        # U consists of 4 vertices
        assert len(U) == 4
        assert U[0] == CY0

        # Orbits in U must be mutually disjoint
        u_orbs = [{u, FLIP[u]} for u in U]
        for i in range(4):
            for j in range(i + 1, 4):
                assert u_orbs[i].isdisjoint(u_orbs[j]), f"Orbits overlap in U for subcase {c}"

        # 42 total orbits - 4 in U = 38 free reps
        fr_U = free_reps(U)
        assert len(fr_U) == 38
        assert y2 == fr_U[0]

        # y2 added to U leaves 37 candidates
        assert len(candidates) == 37
        assert y2 not in candidates
        assert FLIP[y2] not in candidates

        # Candidates are all canonical orbit representatives (k < FLIP[k])
        for cand in candidates:
            assert cand < FLIP[cand]


def test_cube_counts_and_456_total():
    """Verify that each subcase produces exactly 38 cubes, totaling 456 cubes."""
    total_cubes = 0
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_subcase_info(c)
        cubes = info["cubes"]
        assert len(cubes) == 38
        total_cubes += len(cubes)

    assert total_cubes == 456, f"Expected 456 total cubes, got {total_cubes}"


def test_cube_literal_structure():
    """Verify internal literal structure of the 38 cubes per subcase."""
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_subcase_info(c)
        cubes = info["cubes"]
        candidates = info["candidates"]
        y2 = info["y2"]

        cand_vars = [pv(y2, k) for k in candidates]
        assert len(cand_vars) == 37

        # 1. Cubes 0 to 36 (37 positive leaves)
        for i in range(37):
            cube = cubes[i]
            # Length should be i + 1
            assert len(cube) == i + 1
            # First i literals must be negative previous candidate variables
            for j in range(i):
                assert cube[j] == -cand_vars[j]
            # Last literal must be positive candidate variable i
            assert cube[i] == +cand_vars[i]

        # 2. Cube 37 (the 38th leaf: all-negative leaf)
        leaf_37 = cubes[37]
        assert len(leaf_37) == 37
        for j in range(37):
            assert leaf_37[j] == -cand_vars[j]


def test_mutual_exclusion_of_cubes():
    """Verify that no two distinct cubes can be simultaneously satisfied."""
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_subcase_info(c)
        cubes = info["cubes"]

        # Check pairwise incompatibility between any two distinct cubes
        for i in range(len(cubes)):
            lits_i = set(cubes[i])
            for j in range(i + 1, len(cubes)):
                lits_j = set(cubes[j])

                # They must contain at least one conflicting variable
                conflicts = [lit for lit in lits_i if -lit in lits_j]
                assert len(conflicts) > 0, (
                    f"Cubes {i} and {j} in subcase {info['name']} are not mutually exclusive!"
                )


def test_exhaustiveness_property_complete_partition():
    """Verify that the 38 cubes form an exhaustive partition of {0, 1}^37.

    For any truth valuation tau to the 37 variables, exactly one cube evaluates to True:
      - If tau(v_i) = 1 for some i, let i* be the FIRST such index.
        Then v_0=...=v_{i*-1}=0 and v_{i*}=1, which satisfies Cube i* and NO other cube.
      - If tau(v_i) = 0 for ALL 37 variables, Cube 37 is satisfied and NO other cube.
    """
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_subcase_info(c)
        cubes = info["cubes"]
        y2 = info["y2"]
        cand_vars = [pv(y2, k) for k in info["candidates"]]

        def evaluate_cube(cube_lits: List[int], val: Dict[int, bool]) -> bool:
            return all((val[abs(lit)] if lit > 0 else not val[abs(lit)]) for lit in cube_lits)

        # 1. Deterministic test cases:
        # 1a. All variables False -> satisfies cube 37 only
        all_false = {v: False for v in cand_vars}
        sat_indices = [idx for idx, cb in enumerate(cubes) if evaluate_cube(cb, all_false)]
        assert sat_indices == [37]

        # 1b. Single True at position k -> satisfies cube k only
        for k in range(37):
            single_true = {v: (idx == k) for idx, v in enumerate(cand_vars)}
            sat_indices = [idx for idx, cb in enumerate(cubes) if evaluate_cube(cb, single_true)]
            assert sat_indices == [k]

        # 1c. All True -> first True is at index 0, so satisfies cube 0 only
        all_true = {v: True for v in cand_vars}
        sat_indices = [idx for idx, cb in enumerate(cubes) if evaluate_cube(cb, all_true)]
        assert sat_indices == [0]

        # 2. Random valuations test (50 random valuations per subcase)
        rng = random.Random(42 + c[0] + c[2])
        for _ in range(50):
            rand_val = {v: bool(rng.getrandbits(1)) for v in cand_vars}
            sat_indices = [idx for idx, cb in enumerate(cubes) if evaluate_cube(cb, rand_val)]

            # Exactly one cube must be satisfied
            assert len(sat_indices) == 1

            # The satisfied cube must match the first True variable or 37 if all False
            first_true = next((idx for idx, v in enumerate(cand_vars) if rand_val[v]), 37)
            assert sat_indices[0] == first_true
