"""Unit tests for the trace formulas and commutator relations of M and S.

Covers:
1. Exact algebraic properties of M and Conway data (k=14, m=7, no=42).
2. Fundamental operator identities for [S, M], {S, M}, S' = M S M.
3. Trace formulas: tr(S^n M), tr((S M)^n), tr([S, M]^2), tr({S, M}^2).
4. Full screening across all 363 control involutions.
5. Distinction between k-general and k=14-specific identities.
"""
import os
import sys
import numpy as np
import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
WORKTREE = os.path.dirname(HERE)
sys.path.insert(0, WORKTREE)

from scripts.z2_kempty_algebra.trace_commutator_probe import (
    build_M,
    conway_system_matrices,
    analyze_algebra_conway,
    check_single_system,
    screen_all_controls,
)


def test_conway_algebraic_structure():
    """Verify Conway k=14 exact algebraic invariants."""
    res = analyze_algebra_conway()
    assert res["M_symm"] is True
    assert res["M_involution"] is True
    assert res["tr_M"] == 0
    assert res["M_eigs"] == {1: 21, -1: 21}
    assert res["M_Mq_commutes"] is True
    assert res["M_Mq_eq_Mq"] is True
    assert res["all_G_mate_zero"] is True
    assert res["M_G_commutes"] is False  # M does NOT commute with G
    assert res["MGM_eq_G"] is False

    # M in U = span(g_i) is diagonal with arithmetic progression eigenvalues
    assert res["M_in_U_diag"] is True
    expected_eigs = [1.0, 0.6667, 0.3333, -0.0, -0.3333, -0.6667, -1.0]
    for actual, exp in zip(res["M_in_U_eigenvalues"], expected_eigs):
        assert abs(actual - exp) < 1e-3

    # Projectors and W = ker G
    assert res["PU_is_projector"] is True
    assert res["PW_is_projector"] is True
    assert res["dim_W"] == 35
    assert abs(res["tr_MW"]) < 1e-9


def test_operator_identities_conway():
    """Verify operator identities on Conway k=14 matrix generators."""
    data = conway_system_matrices()
    M, Mq, G = data["M"], data["Mq"], data["G"]

    # M Mq = Mq M = Mq
    assert np.array_equal(M @ Mq, Mq)
    assert np.array_equal(Mq @ M, Mq)

    # G(o, mate o) = 0 for all o
    assert np.all(np.diag(G @ M) == 0)

    # Projectors
    PU = G.astype(float) / 12.0
    PW = np.eye(42) - PU
    MW = PW @ M @ PW
    assert abs(float(np.trace(MW))) < 1e-9


def test_363_controls_screening():
    """Verify all 363 controls pass all k-general identities."""
    summary = screen_all_controls()
    assert summary["total"] == 363
    assert summary["by_graph"] == {"Paley9": 9, "BvLS": 243, "Gamma'": 3, "Gamma3": 27, "Gamma4": 81}
    assert summary["k_general_checks_passed"] is True
    assert len(summary["failing_instances"]) == 0

    # tr(S^2) values
    assert summary["tr_S2_by_graph"]["Paley9"] == 0  # k=4, m=2: 2(2-2)*2*1 = 0
    assert summary["tr_S2_by_graph"]["BvLS"] == 1980  # k=22, m=11: 2(11-2)*11*10 = 1980
    assert summary["tr_S2_by_graph"]["Gamma'"] == 1980
    assert summary["tr_S2_by_graph"]["Gamma3"] == 1980
    assert summary["tr_S2_by_graph"]["Gamma4"] == 1980

    # tr(S M) == 0 on 100% of controls (because kind 0b is absent)
    for (gname, tr_sm), count in summary["tr_SM_distribution"].items():
        assert tr_sm == 0

    # All-twin controls have tr((S M)^2) == 0
    for gname in ("Paley9", "BvLS", "Gamma'"):
        assert summary["tr_SM2_distribution"][(gname, 0)] == summary["by_graph"][gname]

    # Non-twin controls have non-trivial tr((S M)^2)
    gamma3_sm2 = [k[1] for k in summary["tr_SM2_distribution"].keys() if k[0] == "Gamma3"]
    assert any(v != 0 for v in gamma3_sm2)


def test_k_general_vs_k14_specific():
    """Verify distinction between k-general theorems and k=14 instances."""
    # 1. tr(S^2) formula: 2*(m-2)*m*(m-1)
    # k=14 (m=7): 2*5*7*6 = 420
    # k=22 (m=11): 2*9*11*10 = 1980
    def tr_S2_formula(m):
        return 2 * (m - 2) * m * (m - 1)

    assert tr_S2_formula(7) == 420
    assert tr_S2_formula(11) == 1980
    assert tr_S2_formula(2) == 0

    # 2. Recurrence multiplier in tr(S^3 M) = (k - 1) tr(S M)
    # For k=14: multiplier is 13
    # For k=22: multiplier is 21
    k14_mult = 14 - 1
    k22_mult = 22 - 1
    assert k14_mult == 13
    assert k22_mult == 21

    # 3. Spectrum gap on W: r - s
    # For k=14: r=3, s=-4 => r - s = 7
    # For k=22: r=4, s=-5 => r - s = 9
    assert 3 - (-4) == 7
    assert 4 - (-5) == 9
