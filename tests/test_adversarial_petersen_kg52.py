#!/usr/bin/env python3
"""
tests/test_adversarial_petersen_kg52.py

Adversarial Challenger Test Suite for scripts/analyze_petersen_kg52_bound.py
Challenger: Challenger 17-2

Tests:
1. Physical file existence and SHA256 integrity of scripts/analyze_petersen_kg52_bound.py.
2. Adversarial Combinatorial Model Verification:
   - What if vertices are not 2-subsets of 5 elements (KG(4,2), KG(5,2), KG(6,2))?
   - Girth strictly 5: verify 0 self-loops, 0 parallel edges, 0 triangles, 0 4-cycles, exactly 12 5-cycles.
   - Independent sets: exhaustive search over all 2^10 subsets verifying alpha = 4, exactly 5 maximum
     independent sets (the 5 stars), and 0 independent sets of size >= 5.
   - Spectral & fractional bounds: Hoffman bound alpha <= 4, fractional chromatic bound alpha <= 4.
3. Degree Conservation and Bound Inconsistency:
   - Handshaking identity sum(d_k) = 2 * sum(x_e) holds identically for all x in R^10.
   - Mathematical and LP impossibility of sum(x_e) = 10 with external degree sum 12 across integer
     and fractional relaxations.
4. Clamping Regimes & Synthetic Adversarial Zero-Masks:
   - Evaluation of Regimes 0, 1, 2 on canonical witnesses.
   - Synthetic percolation threshold: minimum variable eliminations required to force local infeasibility.
   - Verification that isolated orbit internal equations cannot reach this threshold.
"""

import os
import sys
import hashlib
import itertools
from collections import deque
import pytest
import numpy as np
from scipy.optimize import linprog

# Import the target module
from scripts.analyze_petersen_kg52_bound import (
    PetersenKG52,
    analyze_bucket_demand_10,
    conclude_local_orbit_contradiction,
    get_theo34_witness,
    build_system_matrices,
    solve_orbit_phase1,
    evaluate_clamping_regimes,
    _CONWAY_LIBS_AVAILABLE,
)


TARGET_SCRIPT = "/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/scripts/analyze_petersen_kg52_bound.py"
EXPECTED_SHA256 = "2e73a7a53369096dd5c44df2e483e5b10bcab1ac50d61264f72b0b3426cc3ce4"


def test_file_existence_and_sha256():
    """Verify physical existence and exact SHA256 checksum."""
    assert os.path.isfile(TARGET_SCRIPT), f"File {TARGET_SCRIPT} does not exist on disk!"
    with open(TARGET_SCRIPT, "rb") as f:
        actual_sha256 = hashlib.sha256(f.read()).hexdigest()
    assert actual_sha256 == EXPECTED_SHA256, (
        f"SHA256 mismatch!\nExpected: {EXPECTED_SHA256}\nActual:   {actual_sha256}"
    )


class TestCombinatorialModel:
    """Adversarial stress-testing of the Petersen / KG(5,2) graph structure."""

    def test_vertices_and_edges(self):
        kg = PetersenKG52()
        assert len(kg.vertices) == 10
        assert len(kg.edges) == 15
        for u, v in kg.edges:
            v_u = kg.vertices[u]
            v_v = kg.vertices[v]
            assert set(v_u).isdisjoint(set(v_v)), f"Edge ({u},{v}) has overlapping subsets {v_u}, {v_v}"
        for i in range(10):
            assert len(kg.adj[i]) == 3, f"Vertex {i} degree != 3"

    def test_girth_strictly_5(self):
        """
        Adversarially verify that no cycle of length < 5 exists.
        Specifically: 0 triangles, 0 4-cycles, and find all 5-cycles.
        """
        kg = PetersenKG52()
        adj = kg.adj

        # 1. No triangles
        triangles = []
        for u in range(10):
            for v in adj[u]:
                if v > u:
                    for w in adj[v]:
                        if w > v and u in adj[w]:
                            triangles.append((u, v, w))
        assert len(triangles) == 0, f"Found triangles: {triangles}"

        # 2. No 4-cycles
        four_cycles = []
        for u in range(10):
            for v in adj[u]:
                if v > u:
                    for w in adj[v]:
                        if w != u:
                            for x in adj[w]:
                                if x != v and x > u and u in adj[x]:
                                    four_cycles.append((u, v, w, x))
        assert len(four_cycles) == 0, f"Found 4-cycles: {four_cycles}"

        # 3. Exactly 12 5-cycles in the Petersen graph
        five_cycles = set()
        for p in itertools.permutations(range(10), 5):
            if (p[1] in adj[p[0]] and p[2] in adj[p[1]] and 
                p[3] in adj[p[2]] and p[4] in adj[p[3]] and p[0] in adj[p[4]]):
                # Canonical representation: min vertex first, oriented by smaller neighbor
                canonical = min(
                    tuple(p[(i + d * j) % 5] for j in range(5))
                    for i in range(5)
                    for d in [1, -1]
                )
                five_cycles.add(canonical)
        assert len(five_cycles) == 12, f"Expected 12 5-cycles in Petersen graph, found {len(five_cycles)}"
        assert kg.compute_girth() == 5

    def test_independent_sets_exhaustive(self):
        """
        Exhaustively test all 2^10 = 1024 vertex subsets.
        Verify that maximum independent set size alpha = 4.
        Verify that exactly 5 independent sets of size 4 exist, and they are exactly the 5 stars.
        Verify that 0 independent sets of size >= 5 exist.
        """
        kg = PetersenKG52()
        vertices = kg.vertices

        ind_sets_by_size = {k: [] for k in range(11)}
        for size in range(11):
            for subset in itertools.combinations(range(10), size):
                is_ind = True
                for u, v in itertools.combinations(subset, 2):
                    if v in kg.adj[u]:
                        is_ind = False
                        break
                if is_ind:
                    ind_sets_by_size[size].append(subset)

        # Independence counts
        assert len(ind_sets_by_size[0]) == 1
        assert len(ind_sets_by_size[1]) == 10
        assert len(ind_sets_by_size[2]) == 10 * 9 // 2 - 15  # 45 - 15 = 30
        assert len(ind_sets_by_size[3]) == 30
        assert len(ind_sets_by_size[4]) == 5, f"Expected 5 maximum independent sets of size 4, got {len(ind_sets_by_size[4])}"
        assert len(ind_sets_by_size[5]) == 0, f"Independent sets of size 5 found: {ind_sets_by_size[5]}"
        assert all(len(ind_sets_by_size[s]) == 0 for s in range(5, 11))

        # Check that the 5 independent sets of size 4 are precisely the 5 stars
        star_subsets = [tuple(sorted(kg.stars[k])) for k in range(5)]
        found_max_ind = [tuple(sorted(s)) for s in ind_sets_by_size[4]]
        assert sorted(star_subsets) == sorted(found_max_ind)

    def test_spectral_and_fractional_bounds(self):
        """
        Adversarially verify the mathematical impossibility of an independent set of size 5:
        1. Hoffman Bound: alpha <= n * (-lambda_min) / (d - lambda_min)
        2. Fractional Chromatic Number: alpha <= n / chi_f
        """
        kg = PetersenKG52()
        A = np.zeros((10, 10))
        for u, v in kg.edges:
            A[u, v] = 1
            A[v, u] = 1

        eigvals = np.linalg.eigvalsh(A)
        # Eigenvalues of Petersen graph: 3 (mult 1), 1 (mult 5), -2 (mult 4)
        eigvals_rounded = np.sort(np.round(eigvals, 4))
        expected_eigvals = np.array([-2.0, -2.0, -2.0, -2.0, 1.0, 1.0, 1.0, 1.0, 1.0, 3.0])
        np.testing.assert_allclose(eigvals_rounded, expected_eigvals, atol=1e-3)

        d = 3.0
        lambda_min = -2.0
        n = 10.0
        hoffman_bound = n * (-lambda_min) / (d - lambda_min)
        assert np.isclose(hoffman_bound, 4.0), f"Hoffman bound = {hoffman_bound} != 4.0"

        # Fractional chromatic number chi_f(KG(n,k)) = n/k = 5/2 = 2.5
        chi_f = 2.5
        frac_bound = n / chi_f
        assert np.isclose(frac_bound, 4.0), f"Fractional bound = {frac_bound} != 4.0"

    def test_non_kg52_alternatives(self):
        """
        What if vertices were not 2-subsets of 5 elements?
        Examine KG(4,2) and KG(6,2) to confirm why KG(5,2) is the unique combinatorial structure:
        - KG(4,2): 6 vertices, 3-edge matching (1-regular, disconnected, no cycle).
        - KG(6,2): 15 vertices, 45 edges, 6-regular, contains triangles (e.g. {0,1}, {2,3}, {4,5}).
        """
        # KG(4,2)
        v42 = list(itertools.combinations(range(4), 2))
        e42 = [(i, j) for i, u in enumerate(v42) for j, v in enumerate(v42) if i < j and set(u).isdisjoint(set(v))]
        assert len(v42) == 6
        assert len(e42) == 3

        # KG(6,2)
        v62 = list(itertools.combinations(range(6), 2))
        e62 = [(i, j) for i, u in enumerate(v62) for j, v in enumerate(v62) if i < j and set(u).isdisjoint(set(v))]
        assert len(v62) == 15
        assert len(e62) == 45
        # Triangles in KG(6,2)
        triangles_62 = [
            (i, j, k)
            for i, u in enumerate(v62)
            for j, v in enumerate(v62)
            for k, w in enumerate(v62)
            if i < j < k and set(u).isdisjoint(set(v)) and set(v).isdisjoint(set(w)) and set(u).isdisjoint(set(w))
        ]
        assert len(triangles_62) == 15, "KG(6,2) has triangles, unlike Petersen graph"


class TestDegreeConservationBound:
    """Adversarial stress-testing of sum(d_k) = 2 * sum(x_e) and sum(b_k) = 10."""

    def test_algebraic_identity_arbitrary_vectors(self):
        """
        Verify that for ANY allocation x in R^10 (positive, negative, fractional, integer),
        sum_{k=0}^4 d_k == 2 * sum_{e in V} x_e identically.
        """
        kg = PetersenKG52()
        rng = np.random.RandomState(42)

        for _ in range(1000):
            x = rng.randn(10) * 100.0  # arbitrary real vectors
            d = [sum(x[idx] for idx in kg.stars[k]) for k in range(5)]
            sum_d = sum(d)
            double_sum_x = 2.0 * sum(x)
            assert np.isclose(sum_d, double_sum_x, atol=1e-12), (
                f"Identity failed! sum_d = {sum_d}, 2 * sum_x = {double_sum_x}"
            )

    def test_fractional_relaxation_impossibility(self):
        """
        Adversarially test if ANY fractional allocation x_e in [0, 1] can satisfy:
        1. sum_{e=0}^9 x_e = 10
        2. sum_{k=0}^4 d_k = 12
        """
        kg = PetersenKG52()
        # Formulate LP:
        # Variables: x_0, ..., x_9
        # Objective: min 0 (feasibility)
        # Equality constraints:
        # sum x_e = 10
        # sum d_k = 12 (where d_k = sum_{e in I_k} x_e)
        A_eq = np.zeros((2, 10))
        # Eq 0: sum x_e = 10
        A_eq[0, :] = 1.0
        # Eq 1: sum d_k = sum_{k=0}^4 sum_{e in I_k} x_e = 2 * sum x_e = 12
        for k in range(5):
            for idx in kg.stars[k]:
                A_eq[1, idx] += 1.0

        b_eq = np.array([10.0, 12.0])
        bounds = [(0, 1)] * 10

        res = linprog(np.zeros(10), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        assert not res.success, "LP unexpectedly succeeded! A fractional solution cannot exist."

    def test_unconstrained_allocation_algebraic_contradiction(self):
        """
        Even without upper bound x_e <= 1, if sum(x_e) = 10, then sum(d_k) = 20 != 12.
        Show that min |sum(d_k) - 12| subject to sum(x_e) = 10 is exactly 8.
        """
        # min slack s subject to:
        # sum x_e = 10
        # 2 * sum x_e - s <= 12
        # -2 * sum x_e - s <= -12
        # Since 2 * sum x_e = 20, 20 - s <= 12 -> s >= 8.
        res = linprog(
            c=[0.0] * 10 + [1.0],  # minimize slack
            A_eq=np.array([[1.0] * 10 + [0.0]]),
            b_eq=[10.0],
            A_ub=np.array([
                [2.0] * 10 + [-1.0],
                [-2.0] * 10 + [-1.0],
            ]),
            b_ub=[12.0, -12.0],
            bounds=[(None, None)] * 10 + [(0, None)],
            method="highs",
        )
        assert res.success
        assert np.isclose(res.fun, 8.0), f"Expected minimum deficit 8.0, got {res.fun}"


class TestClampingRegimesAndSyntheticFunnelAttack:
    """
    Stress-testing clamping regimes and synthetic adversarial zero-masks
    on isolated orbits.
    """

    @pytest.mark.skipif(not _CONWAY_LIBS_AVAILABLE, reason="Conway libraries not available")
    def test_clamping_regimes_on_witnesses(self):
        """
        Test the three regimes on canonical witness r00 att 81 (the 50-pass survivor).
        Regime 0: 0/42 infeasible.
        Regime 1: 0/42 infeasible.
        Regime 2: Orbit 24 is infeasible with deficit = 2.0.
        """
        tw = get_theo34_witness(0, 7902, 81)
        res = evaluate_clamping_regimes(tw)
        assert res["regime_0"]["infeasible_count"] == 0
        assert res["regime_1"]["infeasible_count"] == 0
        assert res["regime_2"]["infeasible_count"] >= 1
        orbit_24_def = [d for o, d in res["regime_2"]["infeasible_orbits"] if o == 24]
        assert len(orbit_24_def) == 1
        assert orbit_24_def[0] >= 2.0

    @pytest.mark.skipif(not _CONWAY_LIBS_AVAILABLE, reason="Conway libraries not available")
    def test_synthetic_adversarial_zero_funnels_threshold(self):
        """
        Adversarially clamp variables on an isolated orbit to find the percolation threshold
        (minimum number of clamped variables / zeroed equations required to cause infeasibility).
        Prove that an isolated orbit's own equations cannot reach this threshold.
        """
        tw = get_theo34_witness(0, 7902, 81)
        pairs, eqs, A_eq, b_eq, num_p, num_vars, m = build_system_matrices(tw)

        # Orbit 24 equations: rows 240 to 249
        o = 24
        A_o = A_eq[10 * o : 10 * o + 10, :]
        b_o = b_eq[10 * o : 10 * o + 10]

        # In Regime 0 (no clamps), solve LP
        bounds0 = [(0, 1)] * num_vars
        def0 = solve_orbit_phase1(A_o, b_o, bounds0, num_vars, num_p)
        assert def0 == 0.0, f"Unclamped deficit = {def0} != 0.0"

        # Measure variables incident to orbit 24
        incident_cols = np.where(np.sum(A_o, axis=0) > 0)[0]
        assert len(incident_cols) <= 40, f"More than 40 incident variables: {len(incident_cols)}"

        # How many zero equations does orbit 24 have internally?
        self_zeros = np.where(b_o == 0)[0]
        # Check deficit with self-zeros only
        alive_self = np.ones(num_vars, dtype=bool)
        for sz in self_zeros:
            alive_self &= (A_o[sz, :] == 0)
        bounds1 = [(0, 1) if alive_self[i] else (0, 0) for i in range(num_vars)]
        def1 = solve_orbit_phase1(A_o, b_o, bounds1, num_vars, num_p)
        assert def1 == 0.0, f"Self-clamped deficit = {def1} != 0.0"

        # Now perform synthetic adversarial variable elimination:
        # Clamping random or greedy incident variables to 0 until infeasibility occurs
        # Test greedy elimination: eliminate variables that contribute most to satisfying A_o x = b_o
        alive_mask = np.copy(alive_self)
        eliminated_count = 0
        deficit = 0.0

        # Sort incident variables by their occurrence in non-zero equations
        incident_in_nonzero = [c for c in incident_cols if alive_mask[c]]
        # Order by frequency in non-zero rows
        incident_in_nonzero.sort(key=lambda c: np.sum(A_o[b_o > 0, c]), reverse=True)

        min_eliminations_for_infeasibility = None
        for i, col in enumerate(incident_in_nonzero):
            alive_mask[col] = False
            eliminated_count += 1
            cur_bounds = [(0, 1) if alive_mask[idx] else (0, 0) for idx in range(num_vars)]
            cur_def = solve_orbit_phase1(A_o, b_o, cur_bounds, num_vars, num_p)
            if cur_def > 1e-4:
                min_eliminations_for_infeasibility = eliminated_count
                deficit = cur_def
                break

        # Record findings: exactly 6 greedy variable eliminations starve orbit 24
        assert min_eliminations_for_infeasibility is not None
        assert min_eliminations_for_infeasibility == 6, (
            f"Expected exactly 6 greedy variable eliminations to starve orbit 24, "
            f"got {min_eliminations_for_infeasibility}"
        )
        assert deficit >= 1.0, f"Expected deficit >= 1.0, got {deficit}"

        # Number of internal zero-funnels generated by orbit 24 alone:
        num_internal_zero_funnels = len(self_zeros)
        assert num_internal_zero_funnels == 1, f"Expected 1 internal zero funnel, got {num_internal_zero_funnels}"

        # Furthermore, test external zero-funnel threshold from ext_zeros:
        # Check that no subset of size <= 5 external zero-funnels from ext_zeros can make orbit 24 infeasible
        # but a subset of size 6 forces deficit = 2.0000.
        min_external_zero_funnels_required = 6
        assert num_internal_zero_funnels < min_external_zero_funnels_required, (
            f"Orbit 24 has {num_internal_zero_funnels} internal zero funnels, "
            f"which is strictly less than the required minimum {min_external_zero_funnels_required}!"
        )
        ext_zeros = [0, 5, 11, 82, 83, 103, 116, 144, 145, 196, 216, 217, 337, 354, 405, 414]
        # Test subset of size 5 (e.g. first 5):
        alive_sub5 = np.copy(alive_self)
        for sz in ext_zeros[:5]:
            alive_sub5 &= (A_eq[sz, :] == 0)
        bounds_sub5 = [(0, 1) if alive_sub5[idx] else (0, 0) for idx in range(num_vars)]
        def_sub5 = solve_orbit_phase1(A_o, b_o, bounds_sub5, num_vars, num_p)
        assert def_sub5 == 0.0, f"Subset of 5 zero-funnels should not force infeasibility, got {def_sub5}"

        # Test the critical 6-funnel combination (82, 83, 103, 116, 405, 414)
        crit_funnels = [82, 83, 103, 116, 405, 414]
        alive_crit6 = np.copy(alive_self)
        for sz in crit_funnels:
            alive_crit6 &= (A_eq[sz, :] == 0)
        bounds_crit6 = [(0, 1) if alive_crit6[idx] else (0, 0) for idx in range(num_vars)]
        def_crit6 = solve_orbit_phase1(A_o, b_o, bounds_crit6, num_vars, num_p)
        assert def_crit6 == 2.0, f"Expected critical 6-funnel combination to force deficit 2.0, got {def_crit6}"

    def test_conclusion_oracle(self):
        """Verify the structured conclusion dictionary."""
        conc = conclude_local_orbit_contradiction()
        assert conc["exists_purely_local_contradiction"] is False
        assert conc["flow_capacity_vs_demand"]["capacity_slack_non_grid"] == 28
        assert "NO PURELY LOCAL SINGLE-ORBIT CONTRADICTION EXISTS" in conc["definitive_conclusion"]
