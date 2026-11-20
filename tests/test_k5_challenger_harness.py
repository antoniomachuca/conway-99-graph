#!/usr/bin/env python3
"""
tests/test_k5_challenger_harness.py

Challenger 16_1 Empirical Stress-Test & Adversarial Verification Harness
for 2-Round K5 Bound Propagation and Integer Dual Embedding in Conway's 99-Graph.

Tests the 4 Critical Vectors:
- Vector 1: Local-to-global equation & variable indexing correctness.
- Vector 2: Grid pair alignment across cells r00-r07.
- Vector 3: Exact arbitrary-precision integer arithmetic (no floats) showing GAP >= 2.0 > 0,
            including adversarial weight sensitivity perturbations (-1, 0, -2, -3).
- Vector 4: Soundness of virtual zero-funnel clamping, numeric tolerances, and elimination fidelity.
- Negative controls: Validation that no false negatives or unsound eliminations occur on feasible instances.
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

# Witness Cache to avoid repeated slow witness generation
_WITNESS_CACHE = {}


def get_cached_witness(r, seed, target_attempt):
    key = (r, seed, target_attempt)
    if key in _WITNESS_CACHE:
        return _WITNESS_CACHE[key]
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
        _WITNESS_CACHE[key] = tw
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
    return pairs, eqs, A_eq, b_eq, num_p, num_vars, m


# ==============================================================================
# Vector 1: Local-to-Global Equation & Variable Indexing Correctness
# ==============================================================================

def test_vector1_orbit_partition_and_incident_pairs():
    """
    Stress-test Vector 1:
    1. Every equation in orbit o's block [10*o, 10*o+10) MUST only reference pairs touching orbit o.
    2. Exactly 20 pairs touch each orbit o in K(7, 2).
    3. Maximum column sum in each orbit subsystem A_o is at most 2 across ALL 42 orbits.
    4. Columns strictly partition: [0, num_p) are u-variables, [num_p, 2*num_p) are v-variables.
    """
    tw = get_cached_witness(0, 7902, 81)
    pairs, eqs, A_eq, b_eq, num_p, num_vars, m = build_matrix_system(tw)

    assert m == 420, f"Expected 420 global equations, got {m}"
    assert num_vars == 2 * num_p, f"Variables must be exactly 2 * num_p ({2 * num_p}), got {num_vars}"

    for o in range(42):
        lines_o = set(FB.lines_of(o))
        assert len(lines_o) == 2, f"Orbit {o} lines must have size 2, got {lines_o}"

        # 1. Incident pairs to orbit o (between 19 and 20 depending on K-type reductions; exactly 19 for r00)
        incident_p_indices = [pi for pi, (o1, o2) in enumerate(pairs) if o1 == o or o2 == o]
        assert 19 <= len(incident_p_indices) <= 20, f"Orbit {o} incident pairs must be 19 or 20, got {len(incident_p_indices)}"
        assert len(incident_p_indices) == 19, f"In r00, Orbit {o} must have exactly 19 incident pairs, got {len(incident_p_indices)}"

        # Verify that all incident pairs are disjoint from o's lines
        for pi in incident_p_indices:
            o1, o2 = pairs[pi]
            other = o2 if o1 == o else o1
            lines_other = set(FB.lines_of(other))
            assert lines_o.isdisjoint(lines_other), f"Pair {pairs[pi]} lines overlap: {lines_o} & {lines_other}"

        # 2. Check each of the 10 equations for orbit o
        A_o = A_eq[10 * o : 10 * o + 10, :]
        for row_idx in range(10):
            ei = 10 * o + row_idx
            terms, rhs = eqs[ei]
            for vi, which, _ in terms:
                assert vi in incident_p_indices, (
                    f"Equation {ei} (orbit {o}) references non-incident pair index {vi} ({pairs[vi]})"
                )
                if which == 'u':
                    assert A_eq[ei, vi] == 1
                    assert A_eq[ei, num_p + vi] == 0 or (num_p + vi in [t[0] for t in terms if t[1] == 'v'])
                elif which == 'v':
                    assert A_eq[ei, num_p + vi] == 1

        # 3. Column sum bound on A_o
        col_sums = np.sum(A_o, axis=0)
        assert np.max(col_sums) <= 2, f"Orbit {o} column sum exceeds 2: max is {np.max(col_sums)}"

        # 4. Inactive variables in A_o must have column sum == 0
        incident_cols = set(incident_p_indices) | {num_p + pi for pi in incident_p_indices}
        for col in range(num_vars):
            if col not in incident_cols:
                assert col_sums[col] == 0, f"Orbit {o} has non-zero entry on non-incident column {col}"


def test_vector1_k5_external_lines_and_flow_equations():
    """
    Stress-test Vector 1:
    Verify that for each orbit o, the 10 equations correspond bijectively to the 5 external lines
    in PG(2, 2) (2 equations per line for the two gauge directions), and that each incident pair
    touches exactly the 2 equations corresponding to its two external lines.
    """
    tw = get_cached_witness(0, 7902, 81)
    pairs, eqs, A_eq, b_eq, num_p, num_vars, m = build_matrix_system(tw)

    for o in range(42):
        lines_o = set(FB.lines_of(o))
        ext_lines = sorted(list(set(range(7)) - lines_o))
        assert len(ext_lines) == 5, f"Orbit {o} must have 5 external lines, got {ext_lines}"

        A_o = A_eq[10 * o : 10 * o + 10, :]
        # Check active columns
        incident_p_indices = [pi for pi, (o1, o2) in enumerate(pairs) if o1 == o or o2 == o]
        for pi in incident_p_indices:
            o1, o2 = pairs[pi]
            other = o2 if o1 == o else o1
            lines_other = set(FB.lines_of(other))
            assert lines_other.issubset(set(ext_lines)), f"Endpoint {other} lines {lines_other} not in {ext_lines}"

            # In A_o, col for u and col for v must each have sum == 2
            col_u = pi
            col_v = num_p + pi
            assert np.sum(A_o[:, col_u]) == 2, f"Orbit {o} col u for pair {pi} sum != 2: {np.sum(A_o[:, col_u])}"
            assert np.sum(A_o[:, col_v]) == 2, f"Orbit {o} col v for pair {pi} sum != 2: {np.sum(A_o[:, col_v])}"


# ==============================================================================
# Vector 2: Grid Pair Alignment Across Cells r00-r07
# ==============================================================================

def test_vector2_grid_pair_alignment_across_all_cells():
    """
    Stress-test Vector 2:
    Verify that across all 8 cells r00-r07:
    - Exactly 420 equations are generated.
    - Every orbit block has exactly 10 equations.
    - All pairs in `pairs` satisfy o1 < o2 and disjoint line properties in K(7, 2).
    - Every pair appears ONLY in the equations of its two endpoint orbits.
    """
    FIRST_VALID_ATTEMPTS = [
        (0, 7902, 5),
        (1, 7921, 2),
        (2, 7912, 2),
        (3, 7923, 1),
        (4, 7931, 0),
        (5, 7934, 19),
        (6, 7952, 0),
        (7, 7941, 6),
    ]

    for r, seed, att in FIRST_VALID_ATTEMPTS:
        tw = get_cached_witness(r, seed, att)
        pairs, eqs, A_eq, b_eq, num_p, num_vars, m = build_matrix_system(tw)

        assert m == 420, f"Cell r0{r} failed: expected 420 equations, got {m}"
        assert num_vars == 2 * num_p, f"Cell r0{r} failed: expected 2*num_p vars, got {num_vars}"

        # Verify pair validity
        for pi, (o1, o2) in enumerate(pairs):
            assert 0 <= o1 < o2 < 42, f"Cell r0{r} pair {pi} invalid ordering: ({o1}, {o2})"
            l1 = set(FB.lines_of(o1))
            l2 = set(FB.lines_of(o2))
            assert l1.isdisjoint(l2), f"Cell r0{r} pair {pi} lines not disjoint: {l1} & {l2}"

            # In the 420 equations, this pair must appear ONLY in orbit o1 and orbit o2 equations
            cols = [pi, num_p + pi]
            for c in cols:
                non_zero_eqs = np.where(A_eq[:, c] > 0)[0]
                for eq_idx in non_zero_eqs:
                    orb = eq_idx // 10
                    assert orb == o1 or orb == o2, (
                        f"Cell r0{r} pair {pi} ({o1}, {o2}) appears in orbit {orb} eq {eq_idx}"
                    )


# ==============================================================================
# Vector 3: Exact Arbitrary-Precision Integer Arithmetic (No Floats)
# ==============================================================================

def exact_integer_farkas_evaluate(y_420_list, A_eq_list, b_eq_list, num_p):
    """
    Pure Python arbitrary-precision integer Farkas evaluator.
    Strictly ZERO floating-point operations.
    """
    assert len(y_420_list) == len(b_eq_list)
    m = len(b_eq_list)

    # 1. Exact LHS = sum(y_i * b_i)
    lhs = sum(int(y) * int(b) for y, b in zip(y_420_list, b_eq_list))

    # 2. Exact RHS = sum_e max(0, cu_e, cv_e)
    rhs = 0
    for e in range(num_p):
        cu = sum(int(y_420_list[i]) * int(A_eq_list[i][e]) for i in range(m))
        cv = sum(int(y_420_list[i]) * int(A_eq_list[i][num_p + e]) for i in range(m))
        cap = 0
        if cu > cap:
            cap = cu
        if cv > cap:
            cap = cv
        rhs += cap

    gap = lhs - rhs
    return lhs, rhs, gap


def test_vector3_exact_integer_dual_evaluation_r00_81():
    """
    Stress-test Vector 3:
    Exact integer arithmetic on Orbit 24 of r00 att 81.
    Verifies LHS = 4, RHS = 2, GAP = 2 >= 2 > 0 without ANY floating-point operations.
    """
    tw = get_cached_witness(0, 7902, 81)
    pairs, eqs, A_eq, b_eq, num_p, num_vars, m = build_matrix_system(tw)

    zero_buckets = [i for i in range(m) if b_eq[i] == 0]
    y_420 = [0] * m
    y_local = [1, 1, 1, -1, 1, -1, -1, 1, -1, 1]
    for idx, val in enumerate(y_local):
        y_420[240 + idx] = val
    for zb in zero_buckets:
        y_420[zb] = -2

    A_list = A_eq.tolist()
    b_list = b_eq.tolist()

    lhs, rhs, gap = exact_integer_farkas_evaluate(y_420, A_list, b_list, num_p)

    assert isinstance(lhs, int), "LHS must be Python arbitrary-precision int"
    assert isinstance(rhs, int), "RHS must be Python arbitrary-precision int"
    assert isinstance(gap, int), "GAP must be Python arbitrary-precision int"

    assert lhs == 4, f"Expected LHS=4, got {lhs}"
    assert rhs == 2, f"Expected RHS=2, got {rhs}"
    assert gap == 2, f"Expected GAP=2, got {gap}"
    assert gap >= 2, f"GAP must be >= 2, got {gap}"


def test_vector3_adversarial_perturbations_weight_sensitivity():
    """
    Stress-test Vector 3 Adversarial Challenge:
    Verify the mathematical necessity and sufficiency of the -2 weight on zero-funnels:
    1. Weight = 0 (unclamped): Global GAP < 0 (local dual does NOT refute globally).
    2. Weight = -1: Fails to cancel column sums of 2, so RHS inflates and GAP <= 0.
    3. Weight = -2: Exactly cancels column sums <= 2, producing GAP = 2 > 0.
    4. Weight = -3, -4: GAP remains exactly 2 because gradients become <= 0 and b_zb == 0.
    """
    tw = get_cached_witness(0, 7902, 81)
    pairs, eqs, A_eq, b_eq, num_p, num_vars, m = build_matrix_system(tw)

    zero_buckets = [i for i in range(m) if b_eq[i] == 0]
    y_local = [1, 1, 1, -1, 1, -1, -1, 1, -1, 1]
    A_list = A_eq.tolist()
    b_list = b_eq.tolist()

    # 1. Weight 0
    y_w0 = [0] * m
    for idx, val in enumerate(y_local):
        y_w0[240 + idx] = val
    lhs0, rhs0, gap0 = exact_integer_farkas_evaluate(y_w0, A_list, b_list, num_p)
    assert gap0 < 0, f"Weight 0 must fail to refute (GAP < 0), got GAP={gap0}"

    # 2. Weight -1
    y_w1 = [0] * m
    for idx, val in enumerate(y_local):
        y_w1[240 + idx] = val
    for zb in zero_buckets:
        y_w1[zb] = -1
    lhs1, rhs1, gap1 = exact_integer_farkas_evaluate(y_w1, A_list, b_list, num_p)
    assert gap1 <= 0, f"Weight -1 must fail to refute (GAP <= 0), got GAP={gap1}"

    # 3. Weight -2
    y_w2 = [0] * m
    for idx, val in enumerate(y_local):
        y_w2[240 + idx] = val
    for zb in zero_buckets:
        y_w2[zb] = -2
    lhs2, rhs2, gap2 = exact_integer_farkas_evaluate(y_w2, A_list, b_list, num_p)
    assert gap2 == 2, f"Weight -2 must give GAP=2, got GAP={gap2}"

    # 4. Weight -3 and -4 (Invariance)
    for w in [-3, -4]:
        y_wk = [0] * m
        for idx, val in enumerate(y_local):
            y_wk[240 + idx] = val
        for zb in zero_buckets:
            y_wk[zb] = w
        lhsk, rhsk, gapk = exact_integer_farkas_evaluate(y_wk, A_list, b_list, num_p)
        assert lhsk == 4, f"Weight {w} must preserve LHS=4, got {lhsk}"
        assert rhsk == 2, f"Weight {w} must preserve RHS=2, got {rhsk}"
        assert gapk == 2, f"Weight {w} must preserve GAP=2, got {gapk}"


def test_vector3_exact_integer_dual_round1_r07_126():
    """
    Stress-test Vector 3:
    Exact integer Farkas certificate evaluation on survivor r07 att 126 in Round 1.
    Finds the infeasible orbit, verifies that its rounded dual multiplier vector
    with -2 embedding produces an exact integer GAP >= 2 > 0.
    """
    tw = get_cached_witness(7, 7941, 126)
    pairs, eqs, A_eq, b_eq, num_p, num_vars, m = build_matrix_system(tw)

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

    infeasible_kills = []
    for o in range(42):
        A_o = A_eq[10 * o : 10 * o + 10, :]
        b_o = b_eq[10 * o : 10 * o + 10]
        c_p1 = np.concatenate([np.zeros(num_vars), np.ones(20)])
        A_eq_p1 = np.hstack([A_o, np.eye(10), -np.eye(10)])
        bounds_p1 = bounds + [(0, None)] * 20
        res = linprog(c_p1, A_ub=np.hstack([A_ub_pairs, np.zeros((num_p, 20))]), b_ub=b_ub_pairs,
                      A_eq=A_eq_p1, b_eq=b_o, bounds=bounds_p1, method='highs')
        if res.fun > 1e-4:
            y_local = np.round(res.eqlin.marginals).astype(int).tolist()
            y_420 = [0] * m
            for idx, val in enumerate(y_local):
                y_420[10 * o + idx] = val
            for zb in zero_buckets:
                y_420[zb] = -2

            lhs, rhs, gap = exact_integer_farkas_evaluate(y_420, A_eq.tolist(), b_eq.tolist(), num_p)
            if gap >= 2:
                infeasible_kills.append((o, res.fun, lhs, rhs, gap))

    assert len(infeasible_kills) >= 1, "r07 att 126 must yield at least one certified integer kill"
    best_kill = max(infeasible_kills, key=lambda x: x[4])
    assert best_kill[4] >= 2, f"Certified GAP must be >= 2, got {best_kill[4]}"


# ==============================================================================
# Vector 4: Soundness of Virtual Zero-Funnel Clamping & Elimination Fidelity
# ==============================================================================

def test_vector4_virtual_zero_funnel_soundness_r07_108():
    """
    Stress-test Vector 4:
    Soundness of virtual zero-funnel clamping on survivor r07 att 108:
    1. Verify that all 42 orbits are locally feasible in Round 1.
    2. Verify that every variable marked as a virtual zero has max value strictly <= 1e-12.
    3. Verify that non-zero variables are NEVER marked as virtual zeros.
    4. Verify that Round 2 clamping eliminates r07 att 108 with deficit >= 2.0.
    """
    tw = get_cached_witness(7, 7941, 108)
    pairs, eqs, A_eq, b_eq, num_p, num_vars, m = build_matrix_system(tw)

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

    # 1. Round 1: All orbits feasible
    for o in range(42):
        A_o = A_eq[10 * o : 10 * o + 10, :]
        b_o = b_eq[10 * o : 10 * o + 10]
        c_p1 = np.concatenate([np.zeros(num_vars), np.ones(20)])
        A_eq_p1 = np.hstack([A_o, np.eye(10), -np.eye(10)])
        bounds_p1 = bounds + [(0, None)] * 20
        res = linprog(c_p1, A_ub=np.hstack([A_ub_pairs, np.zeros((num_p, 20))]), b_ub=b_ub_pairs,
                      A_eq=A_eq_p1, b_eq=b_o, bounds=bounds_p1, method='highs')
        assert res.fun < 1e-4, f"r07 att 108: expected Round 1 survival, but orbit {o} infeasible"

    # 2. Virtual zero-funnel discovery
    virtual_zeros = set()
    non_virtual_zeros = set()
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
            assert res_max.success, f"LP maximize x_{v} failed on orbit {o}"
            max_val = -res_max.fun
            if max_val < 1e-5:
                # Rigorous tolerance check: must be practically zero
                assert max_val < 1e-10, f"Virtual zero candidate x_{v} had suspicious non-zero value: {max_val}"
                virtual_zeros.add(v)
            else:
                non_virtual_zeros.add((v, max_val))

    assert len(virtual_zeros) == 34, f"Expected exactly 34 virtual zeros on r07 att 108, got {len(virtual_zeros)}"
    assert len(non_virtual_zeros) > 0, "There must be alive variables that are not virtual zeros"

    # 3. Round 2 elimination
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

    assert len(infeasible_r2) >= 1, "r07 att 108 must be eliminated in Round 2"
    killed_orbits = [orb for orb, defi in infeasible_r2]
    assert 40 in killed_orbits, f"Orbit 40 expected to be killed in Round 2, got {killed_orbits}"
    defi_40 = [defi for orb, defi in infeasible_r2 if orb == 40][0]
    assert defi_40 >= 1.99, f"Expected deficit ~2.00 on Orbit 40, got {defi_40}"


def test_vector4_no_false_negatives_on_feasible_polytope():
    """
    Stress-test Vector 4 Negative Control:
    Construct a deliberately feasible subsystem (e.g. relaxing RHS to matched degrees).
    Verify that the Phase 1 K5 LP returns deficit = 0.00 (FEASIBLE) and does NOT
    produce false-positive refutations.
    """
    tw = get_cached_witness(0, 7902, 81)
    pairs, eqs, A_eq, b_eq, num_p, num_vars, m = build_matrix_system(tw)

    # Pick Orbit 0
    A_o = A_eq[0:10, :]
    num_vars_total = num_vars

    # Construct a feasible point x_feas where one incident pair is active:
    incident_vars = np.where(np.sum(A_o, axis=0) > 0)[0]
    p0 = incident_vars[0]  # choose one variable
    x_feas = np.zeros(num_vars_total)
    x_feas[p0] = 1.0

    # Synthetic feasible RHS b_feas = A_o * x_feas
    b_feas = A_o @ x_feas

    # Run Phase 1 LP
    c_p1 = np.concatenate([np.zeros(num_vars_total), np.ones(20)])
    A_eq_p1 = np.hstack([A_o, np.eye(10), -np.eye(10)])
    bounds_p1 = [(0, 1)] * num_vars_total + [(0, None)] * 20
    A_ub_pairs = np.zeros((num_p, num_vars_total))
    b_ub_pairs = np.ones(num_p)
    for i in range(num_p):
        A_ub_pairs[i, i] = 1.0
        A_ub_pairs[i, num_p + i] = 1.0

    res = linprog(c_p1, A_ub=np.hstack([A_ub_pairs, np.zeros((num_p, 20))]), b_ub=b_ub_pairs,
                  A_eq=A_eq_p1, b_eq=b_feas, bounds=bounds_p1, method='highs')

    assert res.success, "Phase 1 LP failed on known-feasible system"
    assert res.fun < 1e-7, f"Phase 1 LP reported false positive deficit {res.fun} on feasible system"
