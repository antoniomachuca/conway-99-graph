#!/usr/bin/env python3
"""tests/test_challenger_m1_gram_oracle.py

Pytest suite for Milestone 1 Challenger verification:
- Independent calculation of C, CTC, B, AN, AN2 on srg(243, 22, 1, 2) controls.
- Validation across twin243, gamma3, gamma4, bvls243.
- Stress-testing of Link Apex Condition (uniqueness, location in Delta vs W vs X).
- Synthetic negative controls: bitflips in C, apex label corruption, structural perturbations.
"""

import os
from pathlib import Path
import pytest
import numpy as np

# Load the independent oracle module from the challenger agent folder
CHALLENGER_DIR = Path(__file__).resolve().parents[1] / ".agents" / "teamwork" / "teamwork_challenger_m1_13_1"
import sys
if str(CHALLENGER_DIR) not in sys.path:
    sys.path.insert(0, str(CHALLENGER_DIR))

from independent_oracle import (
    IndependentSRG,
    IndependentGramOracle,
    AdversarialNegativeControls,
    compare_against_worker_script,
)

DATA_DIR = Path(__file__).resolve().parents[1] / "data" / "controls"


@pytest.fixture(scope="module")
def twin243_srg():
    return IndependentSRG(str(DATA_DIR / "twin243.edges"))


@pytest.fixture(scope="module")
def gamma3_srg():
    return IndependentSRG(str(DATA_DIR / "gamma3_aut864.edges"))


@pytest.fixture(scope="module")
def gamma4_srg():
    return IndependentSRG(str(DATA_DIR / "gamma4_aut3888.edges"))


@pytest.fixture(scope="module")
def bvls_srg():
    return IndependentSRG(str(DATA_DIR / "bvls243.edges"))


def test_primary_triangle_twin243(twin243_srg):
    """Test primary triangle Delta = (12, 134, 217) (delta = 1)."""
    oracle = IndependentGramOracle(twin243_srg, (12, 134, 217))
    gram = oracle.check_gram_identity()
    apex = oracle.analyze_link_apexes()

    assert gram["is_gen_exact"]
    assert gram["is_14_off_diag_exact"]
    assert gram["is_14_diag_shift_exact"]
    assert gram["diag_shift_values"] == [8]
    assert apex["is_sound"]
    assert len(apex["violations"]) == 0
    assert apex["apex_in_delta"] == 30
    assert apex["apex_in_w"] == 54
    assert apex["apex_in_x"] == 6


@pytest.mark.parametrize("tri,exp_delta,exp_w,exp_x", [
    ((3, 12, 21), 2, 48, 12),
    ((0, 1, 2), 10, 0, 60),
])
def test_secondary_triangles_twin243(twin243_srg, tri, exp_delta, exp_w, exp_x):
    oracle = IndependentGramOracle(twin243_srg, tri)
    gram = oracle.check_gram_identity()
    apex = oracle.analyze_link_apexes()

    assert gram["is_gen_exact"]
    assert gram["is_14_off_diag_exact"]
    assert gram["is_14_diag_shift_exact"]
    assert gram["diag_shift_values"] == [8]
    assert apex["is_sound"]
    assert apex["apex_in_delta"] == 30
    assert apex["apex_in_w"] == exp_w
    assert apex["apex_in_x"] == exp_x


def test_secondary_graphs(gamma3_srg, gamma4_srg, bvls_srg):
    cases = [
        (gamma3_srg, (0, 5, 7), 48, 12),
        (gamma3_srg, (0, 9, 18), 36, 24),
        (gamma3_srg, (0, 1, 2), 0, 60),
        (gamma4_srg, (0, 29, 55), 18, 42),
        (gamma4_srg, (0, 3, 6), 24, 36),
        (gamma4_srg, (0, 1, 2), 0, 60),
        (bvls_srg, (0, 1, 2), 0, 60),
    ]
    for srg, tri, exp_w, exp_x in cases:
        oracle = IndependentGramOracle(srg, tri)
        gram = oracle.check_gram_identity()
        apex = oracle.analyze_link_apexes()

        assert gram["is_gen_exact"]
        assert gram["is_14_off_diag_exact"]
        assert gram["is_14_diag_shift_exact"]
        assert gram["diag_shift_values"] == [8]
        assert apex["is_sound"]
        assert apex["apex_in_delta"] == 30
        assert apex["apex_in_w"] == exp_w
        assert apex["apex_in_x"] == exp_x


def test_comparison_with_worker_script():
    comp = compare_against_worker_script(str(DATA_DIR))
    assert comp["all_match"]


def test_negative_controls_bitflip(twin243_srg):
    oracle = IndependentGramOracle(twin243_srg, (12, 134, 217))
    neg = AdversarialNegativeControls(oracle)
    res = neg.test_single_entry_corruption_in_c(num_trials=50)
    assert res["all_detected"]
    assert res["detection_rate"] == 1.0


def test_negative_controls_apex_swap(twin243_srg):
    oracle = IndependentGramOracle(twin243_srg, (12, 134, 217))
    neg = AdversarialNegativeControls(oracle)
    res = neg.test_apex_label_corruption()
    assert res["all_detected"]
    assert res["detection_rate"] == 1.0


def test_negative_controls_structural(twin243_srg):
    oracle = IndependentGramOracle(twin243_srg, (12, 134, 217))
    neg = AdversarialNegativeControls(oracle)
    res = neg.test_structural_matrix_corruptions()
    assert res["corrupt_B_detected"]
    assert res["corrupt_AN_detected"]
    assert res["diag_shift_7_rejected"]
    assert res["diag_shift_9_rejected"]
    assert res["diag_shift_8_accepted"]
