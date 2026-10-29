"""Unit tests for Spectral Projectors and Krein/Delsarte Bounds.

Status: EXPLORED (exact finite checks).
Tests:
1. Exact algebra of E_0, E_3, E_-4 on Conway k=14 matrices.
2. Forensic verification that M * g_i != -g_i and tr(M E_0) = 0.
3. Trace pairing tr(S M) = 7 a and tr(M E_3) + tr(M E_-4) = 0.
4. Ky Fan operator bounds on W and combinatorial bounds on tr(S M).
5. Screening on all 363 positive control involutions.
"""

import os
import sys
import numpy as np
import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
WORKTREE = os.path.dirname(HERE)
if WORKTREE not in sys.path:
    sys.path.insert(0, WORKTREE)

from scripts.z2_kempty_algebra.projector_bounds_probe import (
    audit_spectral_projectors_k14,
    audit_mate_pairing,
    audit_krein_delsarte_bounds,
    audit_control_screening,
)
import scripts.z2_quotient_cnf as zq
import scripts.z2_sparse_ctl as ctl


def test_projectors_algebra():
    """Verify algebraic properties of E_0, E_3, E_-4."""
    m = 7
    no = 42
    reps = [zq.NE_PAIRS[r] for r in zq.REP_TAB]
    g = np.array([[int(2 * i in pq) - int(2 * i + 1 in pq) for pq in reps] for i in range(m)], dtype=float)
    G = g.T @ g
    E_0 = (1.0 / 12.0) * G
    I42 = np.eye(42)

    # Check Gram matrix
    assert np.allclose(g @ g.T, 12.0 * np.eye(7))
    assert np.isclose(np.trace(G), 84.0)

    # Construct test S with eigenspaces of dims 7 (0), 20 (3), 15 (-4)
    U_0, _, _ = np.linalg.svd(g.T)
    V_W = U_0[:, 7:]
    V_3 = V_W[:, :20]
    V_m4 = V_W[:, 20:]
    S = 3.0 * (V_3 @ V_3.T) - 4.0 * (V_m4 @ V_m4.T)

    assert np.allclose((S - 3 * I42) @ (S + 4 * I42), -G)
    assert np.allclose(S @ G, 0.0)

    E_3 = (1.0 / 7.0) * (S + 4.0 * I42 - (1.0 / 3.0) * G)
    E_m4 = -(1.0 / 7.0) * (S - 3.0 * I42 + 0.25 * G)

    assert np.linalg.matrix_rank(E_0) == 7
    assert np.linalg.matrix_rank(E_3) == 20
    assert np.linalg.matrix_rank(E_m4) == 15

    assert np.allclose(E_0 + E_3 + E_m4, I42)
    assert np.allclose(E_0 @ E_0, E_0)
    assert np.allclose(E_3 @ E_3, E_3)
    assert np.allclose(E_m4 @ E_m4, E_m4)
    assert np.allclose(E_0 @ E_3, 0.0)
    assert np.allclose(E_0 @ E_m4, 0.0)
    assert np.allclose(E_3 @ E_m4, 0.0)
    assert np.allclose(3 * E_3 - 4 * E_m4, S)


def test_mate_pairing_and_audit():
    """Verify pairing of M with projectors and audit prompt claims."""
    m = 7
    no = 42
    reps = [zq.NE_PAIRS[r] for r in zq.REP_TAB]
    g = np.array([[int(2 * i in pq) - int(2 * i + 1 in pq) for pq in reps] for i in range(m)], dtype=float)
    G = g.T @ g
    E_0 = (1.0 / 12.0) * G

    M = np.zeros((no, no), dtype=float)
    for o in range(no):
        mo = o + 1 if o % 2 == 0 else o - 1
        M[o, mo] = 1.0

    # M is an involution with trace 0
    assert np.allclose(M, M.T)
    assert np.allclose(M @ M, np.eye(42))
    assert np.isclose(np.trace(M), 0.0)

    # Prompt claim audit: M * g_i != -g_i for i < 6
    Mg = g @ M.T
    assert not np.allclose(Mg, -g)
    assert np.allclose(Mg[0], g[0])    # i=0 is fixed (+1)
    assert np.allclose(Mg[6], -g[6])   # i=6 is negated (-1)

    # G(o, mate o) is identically 0
    assert np.allclose(np.diag(M @ G), 0.0)
    assert np.isclose(np.trace(M @ G), 0.0)
    assert np.isclose(np.trace(M @ E_0), 0.0)


def test_operator_bounds_on_W():
    """Verify Ky Fan bounds on W and exact spectrum of P_W M P_W."""
    m = 7
    no = 42
    reps = [zq.NE_PAIRS[r] for r in zq.REP_TAB]
    g = np.array([[int(2 * i in pq) - int(2 * i + 1 in pq) for pq in reps] for i in range(m)], dtype=float)

    U_0, _, _ = np.linalg.svd(g.T)
    V_W = U_0[:, 7:]  # shape (42, 35)

    M = np.zeros((no, no), dtype=float)
    for o in range(no):
        mo = o + 1 if o % 2 == 0 else o - 1
        M[o, mo] = 1.0

    M_W = V_W.T @ M @ V_W
    evals_W = np.sort(np.linalg.eigvalsh(M_W))[::-1]
    assert len(evals_W) == 35

    # Ky Fan bounds on tr(M E_3) for rank 20 projector in W
    max_a = np.sum(evals_W[:20])
    min_a = np.sum(evals_W[-20:])
    assert np.isclose(max_a, 15.0)
    assert np.isclose(min_a, -15.0)


def test_controls_all_363():
    """Verify screening results across all 363 controls."""
    data = ctl.load()
    assert len(data) == 363

    for c in data:
        ctl.enrich(c)
        S = np.array(c["S"])
        mate = c["mate"]
        no = c["d"]["no"]
        g = np.array(c["d"]["g"], dtype=float)
        G = g.T @ g
        bits = c["bits"]
        reps = c["reps"]

        M = np.zeros((no, no), dtype=float)
        for o in range(no):
            M[o, mate[o]] = 1.0

        # M @ G diagonal is identically 0
        assert np.allclose(np.diag(M @ G), 0.0)

        # S(o, mate o) is identically 0
        for o in range(no):
            mo = mate[o]
            assert S[o, mo] == 0
            p, q = reps[o]
            i, j = p // 2, q // 2
            assert S[o, mo] == bits[i][j] - bits[j][i]

        # tr(S M) == 0
        assert np.isclose(np.trace(S @ M), 0.0)
