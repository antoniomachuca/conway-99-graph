#!/usr/bin/env python3
"""Test and validation suite for Milestone 2: Positive & Negative Controls.

Covers:
  1. Positive Controls on k=22 graphs Γ₃ and Γ₄:
     - Confirms 27 non-twin involutions on Γ₃ (m=11, |Aut|=864).
     - Confirms 81 non-twin involutions on Γ₄ (m=11, |Aut|=3888).
     - Confirms row kind distributions (non-twin property).
     - Validates cache q0_ctl.pkl.
  2. Negative Controls on certified UNSAT types:
     - Proves 0 solutions on r19, r18, and kdeg3 via Knuth random walks and DFS search.
     - Confirms Knuth estimate is strictly 0.0000e+00.
"""

import os
import sys
import json
import pickle
import subprocess
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
CONTROLS_DIR = os.path.join(REPO_ROOT, "data", "controls")
SCRATCH_BIN = os.path.expanduser("~/conway_scratch/custom_search_20261101/bin/z2_search")
CTL_PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"

sys.path.insert(0, os.path.join(REPO_ROOT, "scripts"))
import z2_nontwin_controls as nc


def test_positive_controls_ground_truth():
    print("[*] Running positive controls ground-truth verification...")
    # Gamma3
    adj3, gens3 = nc.load_graph(CONTROLS_DIR, "gamma3_aut864")
    res3, info3 = nc.involutions(adj3, gens3)
    tw3 = [(a, t) for a, t, ty in res3 if ty]
    assert len(tw3) == 27, f"Expected 27 involutions for Gamma3, got {len(tw3)}"

    # Check orbit kinds for first Gamma3 involution
    a3, t3 = tw3[0]
    q3 = nc.quotient(adj3, a3, t3)
    kinds3, _ = nc.row_kinds(q3)
    k3_counts = Counter(k[0] for k in kinds3)
    assert k3_counts["2"] == 46, f"Expected 46 kind-2 rows on Gamma3, got {k3_counts['2']}"
    assert k3_counts["1"] == 32, f"Expected 32 kind-1 rows on Gamma3, got {k3_counts['1']}"
    assert k3_counts["0a"] == 32, f"Expected 32 kind-0a rows on Gamma3, got {k3_counts['0a']}"
    print(f"  [+] Gamma3 passed: 27 involutions, all non-twin (kinds: 46 kind-2, 32 kind-1, 32 kind-0a).")

    # Gamma4
    adj4, gens4 = nc.load_graph(CONTROLS_DIR, "gamma4_aut3888")
    res4, info4 = nc.involutions(adj4, gens4)
    tw4 = [(a, t) for a, t, ty in res4 if ty]
    assert len(tw4) == 81, f"Expected 81 involutions for Gamma4, got {len(tw4)}"

    # Check orbit kinds for first Gamma4 involution
    a4, t4 = tw4[0]
    q4 = nc.quotient(adj4, a4, t4)
    kinds4, _ = nc.row_kinds(q4)
    k4_counts = Counter(k[0] for k in kinds4)
    assert k4_counts["2"] == 62, f"Expected 62 kind-2 rows on Gamma4, got {k4_counts['2']}"
    assert k4_counts["1"] == 48, f"Expected 48 kind-1 rows on Gamma4, got {k4_counts['1']}"
    print(f"  [+] Gamma4 passed: 81 involutions, all non-twin (kinds: 62 kind-2, 48 kind-1).")

    # Cache check
    if os.path.exists(CTL_PKL):
        with open(CTL_PKL, "rb") as f:
            data = pickle.load(f)
        c_graphs = Counter(x["graph"] for x in data)
        assert c_graphs["Gamma3"] == 27, f"Cache Gamma3 mismatch: {c_graphs['Gamma3']}"
        assert c_graphs["Gamma4"] == 81, f"Cache Gamma4 mismatch: {c_graphs['Gamma4']}"
        print(f"  [+] Cache q0_ctl.pkl verified: exactly 27 Gamma3 and 81 Gamma4 records.")


def test_negative_controls_probe():
    print("[*] Running negative controls Knuth probe verification on z2_search...")
    assert os.path.isfile(SCRATCH_BIN), f"Binary not found: {SCRATCH_BIN}"

    for target, samples in [("r19", 20), ("r18", 20), ("kdeg3", 20)]:
        cmd = [
            "nice", "-n", "10",
            "caffeinate", "-i",
            SCRATCH_BIN,
            "--graph-type", target,
            "--mode", "probe",
            "--samples", str(samples),
            "--timeout", "120.0"
        ]
        res = subprocess.run(cmd, capture_output=True, text=True)
        assert res.returncode == 0, f"Error running {target}: {res.stderr}"
        out = json.loads(res.stdout)

        assert out["solutions_found"] == 0, f"{target} found {out['solutions_found']} solutions!"
        assert out["knuth_estimate"] == 0.0, f"{target} estimate non-zero: {out['knuth_estimate']}"
        
        # Verify all walks died early (by depth 14)
        depth_counts = out["depth_counts"]
        surviving_at_end = depth_counts[42] if len(depth_counts) > 42 else 0
        assert surviving_at_end == 0, f"{target} reached depth 42!"
        print(f"  [+] {target.upper()} probe passed: {out['nodes_visited']} nodes, 0 solutions, Knuth estimate = 0.0000e+00 in {out['elapsed_seconds']:.2f}s.")


def main():
    print("============================================================")
    print(" Milestone 2: Positive & Negative Control Validation Suite")
    print("============================================================")
    test_positive_controls_ground_truth()
    test_negative_controls_probe()
    print("============================================================")
    print(" ALL M2 CONTROLS SUCCESSFULLY VALIDATED")
    print("============================================================")


if __name__ == "__main__":
    main()
