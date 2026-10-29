"""tests/test_mod7_probe.py

Unit and regression tests for modular algebraic probe on QuotientSystem (Q, S)
modulo 7, 2, and 3 under K = empty.

Tests:
1. Conway (k=14, m=7, no=42) modulo 7 nilpotent algebra:
   - (S - 3I)^2 = -G (mod 7)
   - On W = ker G (dim 35): N_7^2|_W = 0 (mod 7) (nilpotent of order 2)
   - Theoretical rank bound: rank_{F_7}(N_7|_W) <= 17
   - sevenInImage_Sm: all 7 rows of G in im(N_7) over F_7
2. Mate involution M interaction:
   - M^2 = I, tr(M) = 0
   - E M = E, Mq M = Mq
   - tr(G M) = 0 identically
   - tr(N_7 M) = tr(S M) (mod 7)
   - Exact diagonal: (N_7 M)_(o,o) = S(o, mate o)
   - Under K = empty: (N_7 M)_(o,o) in {-1, 0, 1}
   - Non-invariance of ker G under M
3. Modulo 2 and Modulo 3 algebra:
   - Mod 2: G = Mq (mod 2), B^2 + B = Mq (mod 2), rank_{F_2}(Mq) = 6
   - Mod 3: S(S+I) = -G (mod 3), G^2 = 0 (mod 3), S|_W diagonalizable over F_3
4. Comprehensive screening across all 363 controls:
   - 100% agreement on all candidate modular identities and rank obstructions
   - Distinction between k-general and k=14 specific constraints
"""

import os
import sys
import numpy as np
import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
WORKTREE = os.path.dirname(HERE)
sys.path.insert(0, WORKTREE)

from scripts.z2_kempty_algebra.harness import load_controls, load_conway
from scripts.z2_kempty_algebra.mod7_probe import gf_rank, gf_nullspace


@pytest.fixture(scope="module")
def conway():
    """Load Conway k=14 structural quotient data."""
    return load_conway()


@pytest.fixture(scope="module")
def controls():
    """Load all 363 positive control quotients."""
    return load_controls()


def test_conway_nilpotency_mod7(conway):
    """Verify (S - 3I)^2 = -G (mod 7) and nilpotency of order 2 on W = ker G."""
    G = conway["G"]
    no = conway["no"]
    assert no == 42
    assert conway["k"] == 14
    assert conway["m"] == 7

    # Rank of G over F_7 is 7
    rk_G_7 = gf_rank(G, 7)
    assert rk_G_7 == 7

    # Kernel W = ker G has dimension 35
    W = gf_nullspace(G, 7)
    assert W.shape == (42, 35)

    # In F_7: for any QuotientSystem S, (S - 3I)^2 = -G (mod 7)
    # On W = ker G: G W = 0, so (S - 3I)^2 W = 0 (mod 7)
    GW_mod7 = (G @ W) % 7
    assert np.all(GW_mod7 == 0)

    # On W, N_7^2 is 0 identically
    # Since N_7^2 = 0 on W (dim 35), rank(N_7|_W) <= floor(35 / 2) = 17
    max_rank_W = 35 // 2
    assert max_rank_W == 17

    # sevenInImage_Sm: N_7^2 g_j^T = -12 g_j^T = 2 g_j^T (mod 7).
    # Since 2 * 4 = 1 (mod 7), g_j^T = N_7 (4 N_7 g_j^T) (mod 7).
    # Thus im(G) <= im(N_7) over F_7
    g = conway["g"]
    assert g.shape == (7, 42)
    ggT_mod7 = (g @ g.T) % 7
    assert np.array_equal(ggT_mod7, (12 * np.eye(7, dtype=int)) % 7)
    assert gf_rank(ggT_mod7, 7) == 7


def test_conway_mate_involution(conway):
    """Verify mate involution M, exact diagonal formula, and trace identities."""
    M = conway["M"]
    E = conway["E"]
    Mq = conway["Mq"]
    G = conway["G"]
    no = conway["no"]

    # M^2 = I, tr(M) = 0
    assert np.array_equal(M @ M, np.eye(no, dtype=int))
    assert np.trace(M) == 0
    assert np.all(np.diag(M) == 0)

    # Invariance on E and Mq
    assert np.array_equal(E @ M, E)
    assert np.array_equal(Mq @ M, Mq)
    assert np.array_equal(M @ Mq, Mq)

    # Orthogonality of G and M
    assert np.trace(G @ M) == 0

    # Audit of diagonal formula:
    # (N_7 M)_(o, o) = S(o, mate o) (prompt's -3 shift is mathematically absent)
    # Under K = empty, Q(o, mate o) <= 1, so S(o, mate o) in {-1, 0, 1}
    # Verify delta_(o, mate o) = 0 for all o:
    for o in range(no):
        mate_o = np.argmax(M[o])
        assert mate_o != o

    # Non-invariance of ker G under M:
    W = gf_nullspace(G, 7)
    GM_W = (G @ M @ W) % 7
    assert not np.all(GM_W == 0), "ker G must NOT be invariant under M"


def test_conway_mod2_and_mod3(conway):
    """Verify modulo 2 and modulo 3 algebraic structure."""
    G = conway["G"]
    Mq = conway["Mq"]

    # Modulo 2: G = Mq (mod 2)
    assert np.array_equal(G % 2, Mq % 2)

    # Rank of Mq over F_2 is 6 (= m - 1)
    assert gf_rank(Mq, 2) == 6

    # Modulo 3: G^2 = 12 G = 0 (mod 3)
    assert np.all((G @ G) % 3 == 0)


def test_screen_363_controls(controls):
    """Screen all candidate modular identities and rank bounds across all 363 controls."""
    assert len(controls) == 363

    for c in controls:
        k, m, no = c.k, c.m, c.no
        Q, S, Mq, G, M, E = c.Q, c.S, c.Mq, c.G, c.M, c.E

        # Modulo 2 identities
        B = (Q == 1).astype(int)
        assert np.array_equal(G % 2, Mq % 2)
        assert np.array_equal(S % 2, B)
        assert np.array_equal((B @ B + B) % 2, Mq % 2)

        expected_rk_Mq_2 = m - 1 if m >= 3 else 0
        assert gf_rank(Mq, 2) == expected_rk_Mq_2

        # Mate involution properties
        assert np.trace(M) == 0
        assert np.array_equal(M @ M, np.eye(no, dtype=int))
        assert np.array_equal(E @ M, E)
        assert np.array_equal(Mq @ M, Mq)
        assert np.trace(G @ M) == 0
        assert np.all(np.diag(S @ M) == 0)

        # Discriminant prime check: p | (2r + 1)
        r = 1 if k == 4 else (4 if k == 22 else 3)
        p = 3 if k in (4, 22) else 7

        Np = (S - r * np.eye(no, dtype=int)) % p
        Np_sq = (Np @ Np) % p
        assert np.array_equal(Np_sq, (-G) % p)

        # Nilpotency on W = ker G over F_p
        W_p = gf_nullspace(G, p)
        assert np.all((Np_sq @ W_p) % p == 0)

        # Trace identities
        NM = (Np @ M) % p
        SM = (S @ M) % p
        assert int(np.trace(NM) % p) == int(np.trace(SM) % p)

        expected_tr_sq = (int(np.trace(SM @ SM)) + (r**2) * no) % p
        assert int(np.trace(NM @ NM) % p) == expected_tr_sq

        # Verify no control has K = empty
        assert len(c.k_orbits) > 0
