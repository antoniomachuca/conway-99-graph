"""Unit tests for the Z2 K-empty algebra and screening harness.

Verifies:
  - 100% of the 363 positive-control involutions load cleanly without error.
  - Correct family distribution: Paley9 (9), BvLS (243), Gamma' (3), Gamma3 (27), Gamma4 (81).
  - Exact matrix dimensions and involution properties for M, E, Mq, G, g.
  - Exact characterization of K, tr(S * M), M * g_i, and tr(M|_W).
  - `screen_identity` API functionality and reporting.
"""
import os
import sys
import numpy as np
import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
WORKTREE = os.path.dirname(HERE)
sys.path.insert(0, WORKTREE)

from scripts.z2_kempty_algebra.harness import (
    load_controls,
    load_conway,
    characterize_k,
    verify_m_action_on_g,
    verify_tr_m_on_ker_g,
    screen_identity,
)


@pytest.fixture(scope="module")
def controls():
    """Load all controls once for the test session."""
    return load_controls()


def test_load_all_363_controls(controls):
    """Verify exactly 363 controls load with the expected family breakdown."""
    assert len(controls) == 363

    by_family = {}
    for c in controls:
        by_family[c.graph] = by_family.get(c.graph, 0) + 1

    assert by_family["Paley9"] == 9
    assert by_family["BvLS"] == 243
    assert by_family["Gamma'"] == 3
    assert by_family["Gamma3"] == 27
    assert by_family["Gamma4"] == 81


def test_load_conway():
    """Verify Conway 99 structural quotient data."""
    cw = load_conway()
    assert cw["k"] == 14
    assert cw["m"] == 7
    assert cw["no"] == 42
    assert cw["M"].shape == (42, 42)
    assert cw["E"].shape == (7, 42)
    assert cw["Mq"].shape == (42, 42)
    assert cw["G"].shape == (42, 42)
    assert cw["g"].shape == (7, 42)
    assert np.array_equal(cw["M"], cw["M"].T)
    assert np.array_equal(cw["M"] @ cw["M"], np.eye(42, dtype=np.int64))


def test_matrix_properties_across_all_controls(controls):
    """Verify mathematical properties of M, E, Mq, G, g across all 363 controls."""
    for c in controls:
        no = c.no
        m = c.m

        # Dimensions
        assert c.M.shape == (no, no)
        assert c.E.shape == (m, no)
        assert c.Mq.shape == (no, no)
        assert c.G.shape == (no, no)
        assert c.g.shape == (m, no)

        # M is symmetric permutation matrix with M^2 = I and zero diagonal
        assert np.array_equal(c.M, c.M.T)
        assert np.array_equal(c.M @ c.M, np.eye(no, dtype=np.int64))
        assert np.all(np.diag(c.M) == 0)

        # Gram definitions
        assert np.array_equal(c.Mq, c.E.T @ c.E)
        assert np.array_equal(c.G, c.g.T @ c.g)

        # G at mate is 0, Mq at mate is 2
        assert np.all(np.diag(c.G @ c.M) == 0)
        assert np.all(np.diag(c.Mq @ c.M) == 2)


def test_k_characterization(controls):
    """Characterize K = { o : Q(o, mate o) = 2 } and trace(S * M)."""
    res = characterize_k(controls)
    assert res["total_controls"] == 363
    # 0 of 363 controls have K = empty
    assert res["k_empty_count"] == 0

    # Minimum |K| is 1 (Paley9) and 23 (Gamma3)
    assert res["k_size_dist"] == {1: 9, 23: 27, 31: 81, 55: 246}

    # Q at mate is strictly in {0, 2} on all controls (never 1)
    assert set(res["q_mate_dist"].keys()) == {0, 2}

    # S at mate is strictly 0 on all controls
    assert set(res["s_mate_dist"].keys()) == {0}

    # tr(S * M) is strictly 0 on all controls
    assert res["tr_sm_dist"] == {0: 363}


def test_m_action_on_g(controls):
    """Verify action of M on g_i: does M * g_i = -g_i hold for all i?"""
    res = verify_m_action_on_g(controls)
    # Does NOT hold for all i simultaneously
    assert res["all_i_pass"] == 0
    # Holds for final edge i = m - 1
    assert res["last_i_pass"] == 363
    # M * g_0 == +g_0 holds for initial edge
    assert res["first_i_pos_pass"] == 363


def test_tr_m_on_ker_g(controls):
    """Verify trace of M on W = ker G."""
    res = verify_tr_m_on_ker_g(controls)
    # Claim of tr(M|_W) = 7 is 0/363
    assert res["expected_claim_7_passed"] == 0
    # Exact value is 0.0 on all controls and on Conway
    assert res["tr_values_on_controls"] == {0.0: 363}
    assert res["tr_on_conway"] == 0.0


def test_screen_identity_api(controls):
    """Verify screen_identity API handles true and false identities cleanly."""
    # Identity that passes 100%
    id_true = screen_identity(
        lambda dd, Q, S, M, E, Mq, G, g: bool(np.all(np.diag(Mq @ M) == 2)),
        "Mq(o, mate o) == 2",
        controls=controls,
        verbose=False,
    )
    assert id_true["passed"] == 363
    assert id_true["failed"] == 0
    assert id_true["by_family"]["BvLS"]["passed"] == 243

    # Identity that fails (e.g. K == empty)
    id_false = screen_identity(
        lambda dd, Q, S, M, E, Mq, G, g: bool(np.all(np.diag(Q @ M) <= 1)),
        "K == empty (Q(o, mate o) <= 1)",
        controls=controls,
        verbose=False,
    )
    assert id_false["passed"] == 0
    assert id_false["failed"] == 363
    assert id_false["by_family"]["BvLS"]["failed"] == 243
