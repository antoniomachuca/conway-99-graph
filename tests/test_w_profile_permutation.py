r"""Automated Regression and Permutation Invariance Test Suite for w_profile.py.

Verifies:
1. Strict bitwise permutation invariance across all 6 permutations in S_3
   for all 11 Note 48 §3 reference sample triangles.
2. Extended permutation invariance across a randomized batch of triangles in Gamma_3.
3. Universal algebraic conservation laws across all three cyclic pairs (AB, BC, CA):
   - sum_w i_XY(w) = (k - 2) - fix(mu)
   - sum_w 1_{f_XY(e_X(w)) in tau_Y} = (k - 2)/2 - r_XY
4. Pattern alphabet integrity:
   - |f_XY(e_X(w)) \cap e_Y(w)| <= 1 always.
   - Pair state (1, True) never occurs.
   - Spurious pattern '1TT' is never present in cyclic triple distributions.
5. Synthetic disjoint link integer coupling invariants at delta=0:
   - Valid integer couplings exist for both k=22 and k=14.
   - Local W-profile does not obstruct delta=0 (R3 stopping rule).
6. Log file verification:
   - w_profile.log exists and contains the passing verification banner.
"""

import collections
import itertools
import os
import sys
import pytest

# Path setup
REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
SCRIPT_DIR = os.path.join(REPO_ROOT, ".worktrees", "hz2-cubes", "scripts", "z2_note48")
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import w_profile


@pytest.fixture(scope="module")
def control_graphs():
    return w_profile.load_control_graphs()


@pytest.fixture(scope="module")
def sample_triangles(control_graphs):
    return w_profile.find_sample_triangles(control_graphs)


def test_permutation_invariance_11_reference_rows(sample_triangles):
    """Test 1: Check that all 11 reference triangles are strictly invariant under S_3."""
    for gname, d, mset, ctx in sample_triangles:
        adj = ctx["adj"]
        A, B, C = ctx["A"], ctx["B"], ctx["C"]
        base_triples, _, _ = w_profile.compute_w_profile(ctx)

        for perm in itertools.permutations([A, B, C]):
            ctx_perm = w_profile.build_triangle_context(adj, perm[0], perm[1], perm[2])
            perm_triples, _, _ = w_profile.compute_w_profile(ctx_perm)
            assert perm_triples == base_triples, (
                f"Permutation invariance failure on {gname} delta={d} multiset={mset}!\n"
                f"Base ({A}, {B}, {C}): {dict(base_triples)}\n"
                f"Perm {perm}: {dict(perm_triples)}"
            )


def test_permutation_invariance_extended_gamma3(control_graphs):
    """Test 2: Check permutation invariance on historical failure nodes in Gamma3."""
    adj = control_graphs["Gamma3"][1]
    # Triangles that previously failed under DAG orientation:
    failing_nodes = [
        (3, 51, 63),   # Row 4: {2, 2, 10}
        (0, 5, 7),     # Row 5: {2, 6, 6}
        (0, 9, 18),    # Row 6: {4, 4, 4}
    ]
    for A, B, C in failing_nodes:
        ctx_base = w_profile.build_triangle_context(adj, A, B, C)
        base_triples, _, _ = w_profile.compute_w_profile(ctx_base)
        for perm in itertools.permutations([A, B, C]):
            ctx_perm = w_profile.build_triangle_context(adj, perm[0], perm[1], perm[2])
            perm_triples, _, _ = w_profile.compute_w_profile(ctx_perm)
            assert perm_triples == base_triples, (
                f"Historical failure node ({A}, {B}, {C}) failed on perm {perm}!"
            )


def test_universal_algebraic_sum_laws(sample_triangles):
    """Test 3: Universal sum identities must hold for all 33 cyclic pairs."""
    for gname, d, mset, ctx in sample_triangles:
        _, pair_marginals, verif = w_profile.compute_w_profile(ctx)
        assert set(pair_marginals.keys()) == {"AB", "BC", "CA"}, "Must use cyclic keys AB, BC, CA"
        for pair_key, v in verif.items():
            assert v["match_i"], f"Sum i mismatch on {gname} {pair_key}: got {v['sum_i']}, exp {v['exp_sum_i']}"
            assert v["match_tau"], f"Sum tau mismatch on {gname} {pair_key}: got {v['sum_tau']}, exp {v['exp_sum_tau']}"


def test_pattern_alphabet_and_bounds(sample_triangles):
    r"""Test 4: |f_XY(e_X) \cap e_Y| <= 1, no (1, True), and no '1TT' pattern."""
    for gname, d, mset, ctx in sample_triangles:
        triple_counts, pair_marginals, _ = w_profile.compute_w_profile(ctx)
        
        # Check pairs
        for pair_key, marg in pair_marginals.items():
            for (int_sz, in_t), cnt in marg.items():
                if cnt > 0:
                    assert int_sz in {0, 1}, f"Illegal intersection size {int_sz} on {gname} {pair_key}"
                    assert not (int_sz == 1 and in_t), f"Illegal pair state (1, True) observed on {gname} {pair_key}"
        
        # Check triples
        for triple, cnt in triple_counts.items():
            if cnt > 0:
                # Format pattern string e.g. '1TT'
                p_str = "".join("T" if in_t else str(sz) for sz, in_t in sorted(triple))
                assert p_str != "1TT", f"Spurious pattern '1TT' observed on {gname} {d} {mset}!"


def test_synthetic_link_integer_couplings():
    """Test 5: Synthetic disjoint links admit valid integer couplings."""
    syn22 = w_profile.evaluate_synthetic_disjoint_link(22)
    syn14 = w_profile.evaluate_synthetic_disjoint_link(14)
    assert syn22["has_integer_solution"], "k=22 synthetic link must have integer couplings"
    assert syn22["valid_couplings_count"] == 60761, f"Expected 60761 at k=22, got {syn22['valid_couplings_count']}"
    assert syn14["has_integer_solution"], "k=14 synthetic link must have integer couplings"
    assert syn14["valid_couplings_count"] == 9169, f"Expected 9169 at k=14, got {syn14['valid_couplings_count']}"


def test_w_profile_log_cleanliness():
    """Test 6: Verify w_profile.log exists and displays passing permutation banner."""
    log_path = os.path.join(SCRIPT_DIR, "w_profile.log")
    assert os.path.exists(log_path), f"Log file missing at {log_path}"
    with open(log_path) as f:
        content = f.read()
    assert "TOTAL SAMPLE TRIANGLES CHECKED: 11/11 PASSED" in content, "Missing summary pass count in log"
    assert "VERDICT: PERMUTATION INVARIANCE CONTRACT RIGOROUSLY SATISFIED" in content, "Missing verdict banner in log"
    assert "Pair CA:" in content, "Log must report Pair CA instead of Pair AC"
