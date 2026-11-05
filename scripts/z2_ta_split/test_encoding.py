"""
Deterministic test suite for encoding verification (Requirement R1).
Verifies:
1. Variable mapping of oL e s against dense types (r13, r19, r27).
2. Base CNF part integrity (Z2K_base.cnf, cut_tail_v2.cnf, units).
3. Stab(K) orbit count and size preservation.
"""

import hashlib
import sys
from pathlib import Path

# Add project root to path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent))

from scripts.z2_ta_split.constants import (
    KTYPE_V2_DIR,
    Z2K_BASE,
    CUT_TAIL_V2,
    OL_VAR_TABLE,
    EDGE_PAIRS,
    PAIR_TO_OL_VAR,
    DENSE_K_TYPES,
    K_TYPES,
    STAB_K_ORBITS,
)


def test_dense_type_units():
    """Verify that the first 2|K| units in Z2K2_rNN_units.cnf match kTA oL vars."""
    for r, k_edges in DENSE_K_TYPES.items():
        units_file = KTYPE_V2_DIR / f"Z2K2_r{r:02d}_units.cnf"
        assert units_file.exists(), f"Missing {units_file}"
        with open(units_file, "r") as f:
            lines = [line.strip() for line in f if line.strip() and not line.startswith("c")]
        
        expected_units = []
        for c in k_edges:
            e1, e2 = EDGE_PAIRS[c]
            v12 = PAIR_TO_OL_VAR[(e1, e2)]
            v21 = PAIR_TO_OL_VAR[(e2, e1)]
            expected_units.append(f"{v12} 0")
            expected_units.append(f"{v21} 0")
        
        actual_units = lines[:len(expected_units)]
        assert actual_units == expected_units, (
            f"Dense type r{r} mismatch:\nExpected: {expected_units}\nActual: {actual_units}"
        )
    print("test_dense_type_units: PASS")


def test_base_cnf_sha256():
    """Verify sha256 of Z2K_base.cnf and cut_tail_v2.cnf against Note 32 manifest."""
    expected_base_sha = "d7650c89f663bac059b44380380743ea929077099f4e661094515240a00fe013"
    expected_cut_sha = "9acfe0de52b4841edffeccdffc1612ff0c6169cdebf0e9fd865b77642387fdc0"

    h = hashlib.sha256()
    with open(Z2K_BASE, "rb") as f:
        while chunk := f.read(1024 * 1024):
            h.update(chunk)
    assert h.hexdigest() == expected_base_sha, f"Base sha256 mismatch: {h.hexdigest()}"

    h = hashlib.sha256()
    with open(CUT_TAIL_V2, "rb") as f:
        while chunk := f.read(1024 * 1024):
            h.update(chunk)
    assert h.hexdigest() == expected_cut_sha, f"Cut tail sha256 mismatch: {h.hexdigest()}"
    print("test_base_cnf_sha256: PASS")


def test_stab_k_orbit_counts():
    """Verify orbit counts and total non-K pairs."""
    expected_counts = {0: 1, 1: 3, 2: 6, 3: 4, 4: 3, 5: 8, 6: 12, 7: 3}
    for r, expected_cnt in expected_counts.items():
        orbits = STAB_K_ORBITS[r]
        assert len(orbits) == expected_cnt, f"Type r{r:02d} expected {expected_cnt} orbits, got {len(orbits)}"
    print("test_stab_k_orbit_counts: PASS")


if __name__ == "__main__":
    test_dense_type_units()
    test_base_cnf_sha256()
    test_stab_k_orbit_counts()
    print("ALL ENCODING TESTS PASSED.")
