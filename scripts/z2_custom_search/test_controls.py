#!/usr/bin/env python3
"""Validation and Controls Test Suite for z2_custom_search Prototype.

Requirements:
1. Row-by-row prefix pruning verification on known Γ₃ (27) and Γ₄ (81) quotients.
   - Evaluates the compiled C++ engine binary z2_search with --fixed-prefix and --mode check.
   - Every prefix must satisfy all pruning constraints implemented in the engine:
     (a) Prefix counts (cnt_2 <= 1, cnt_1 <= k - 4)
     (b) Block sum linear inequalities (Ue)
     (c) Dot product quadratic inequalities (U)
     (d) Partner choice constraints and capacity allowances
     (e) Suffix capacity bounds for remaining ones (rem_dot_cap, rem_block_cap)
2. Prefix completion testing on compiled C++ binary z2_search:
   - Verifies that prefixes k = 100, 101, 44, 40 on Γ₃ are solved to completion,
     matching the ground-truth quotient with 0 discrepancies.
3. Negative control checks on certified UNSAT types (kdeg3, r19):
   - Confirms zero false-positive solutions.
   - Records past 300 s DFS search baselines (all TIMEOUT).
4. Exits with non-zero return code on any failure.
"""

import os
import sys
import json
import pickle
import subprocess
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SCRATCH_BIN = os.path.expanduser("~/conway_scratch/custom_search_20261101/bin/z2_search")

CACHE_PATHS = [
    os.path.join(HERE, "..", "ctl_cache.pkl"),
    os.path.join(HERE, "..", "..", "scripts", "ctl_cache.pkl"),
    "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl",
]


def load_control_records():
    for p in CACHE_PATHS:
        if os.path.isfile(p):
            with open(p, "rb") as f:
                data = pickle.load(f)
            return data
    raise FileNotFoundError(f"None of the control cache files exist: {CACHE_PATHS}")


def ensure_binary():
    if not os.path.isfile(SCRATCH_BIN):
        print(f"[*] Compiling binary {SCRATCH_BIN}...", file=sys.stderr)
        res = subprocess.run(["make", "-C", HERE], capture_output=True, text=True)
        if res.returncode != 0:
            print(f"[-] Build failed:\n{res.stderr}", file=sys.stderr)
            sys.exit(1)
    return SCRATCH_BIN


def verify_quotient_on_engine(bin_path, rec, tmp_dir):
    """Feed known quotient to C++ binary z2_search with --fixed-prefix and --mode check."""
    d = rec['d']
    Q = rec['Q']
    graph_name = rec.get('graph', 'Gamma3')
    mate = [next(w for w in range(d['no']) if w != o and d['Mq'][o][w] == 2) for o in range(d['no'])]
    k_orbits = [o for o in range(d['no']) if Q[o][mate[o]] == 2]

    inst_json = {
        'graph': graph_name,
        'm': d['m'],
        'no': d['no'],
        'k': d['k'],
        'E': d['E'],
        'mate': mate,
        'k_orbits': k_orbits,
    }

    inst_path = os.path.join(tmp_dir, f"{graph_name}_{rec.get('idx', 0)}_inst.json")
    prefix_path = os.path.join(tmp_dir, f"{graph_name}_{rec.get('idx', 0)}_prefix.json")

    with open(inst_path, "w") as f:
        json.dump(inst_json, f)
    with open(prefix_path, "w") as f:
        json.dump(Q, f)

    cmd = [
        "nice", "-n", "10",
        "caffeinate", "-i",
        bin_path,
        "--input-json", inst_path,
        "--fixed-prefix", prefix_path,
        "--mode", "check",
        "--timeout", "10.0"
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        return False, f"Engine execution failed with code {res.returncode}: {res.stderr}"

    try:
        out = json.loads(res.stdout)
    except json.JSONDecodeError:
        return False, f"Invalid JSON output from engine: {res.stdout}"

    if out.get("status") != "VERIFIED":
        return False, f"Engine status: {out.get('status')}"

    return True, "OK"


def test_positive_controls():
    bin_path = ensure_binary()
    print("[*] Task 2.1: Running row-by-row prefix pruning verification on Γ₃ and Γ₄ quotients using C++ engine...")
    data = load_control_records()

    with tempfile.TemporaryDirectory() as tmp_dir:
        g3_records = [x for x in data if x.get("graph") == "Gamma3"]
        assert len(g3_records) == 27, f"Expected 27 Gamma3 records, got {len(g3_records)}"

        print(f"  Verifying all {len(g3_records)} Γ₃ quotients row-by-row (110 rows each) in C++...")
        t0 = time.time()
        for idx, rec in enumerate(g3_records):
            rec['idx'] = idx
            ok, msg = verify_quotient_on_engine(bin_path, rec, tmp_dir)
            if not ok:
                print(f"  [-] ERROR: Γ₃ quotient #{idx} failed pruning in C++ engine: {msg}", file=sys.stderr)
                sys.exit(1)
        print(f"  [+] Γ₃ PASSED: 27/27 quotients passed all 110 row-by-row prefix checks in C++ ({time.time() - t0:.2f} s).")

        g4_records = [x for x in data if x.get("graph") == "Gamma4"]
        assert len(g4_records) == 81, f"Expected 81 Gamma4 records, got {len(g4_records)}"

        print(f"  Verifying all {len(g4_records)} Γ₄ quotients row-by-row (110 rows each) in C++...")
        t0 = time.time()
        for idx, rec in enumerate(g4_records):
            rec['idx'] = idx
            ok, msg = verify_quotient_on_engine(bin_path, rec, tmp_dir)
            if not ok:
                print(f"  [-] ERROR: Γ₄ quotient #{idx} failed pruning in C++ engine: {msg}", file=sys.stderr)
                sys.exit(1)
        print(f"  [+] Γ₄ PASSED: 81/81 quotients passed all 110 row-by-row prefix checks in C++ ({time.time() - t0:.2f} s).")

        # End-to-end prefix completion checks
        print("  Verifying prefix completions on C++ engine (k = 100, 101, 44, 40)...")
        rec0 = g3_records[0]
        d0 = rec0['d']
        Q0 = rec0['Q']
        mate0 = [next(w for w in range(d0['no']) if w != o and d0['Mq'][o][w] == 2) for o in range(d0['no'])]
        k_orbits0 = [o for o in range(d0['no']) if Q0[o][mate0[o]] == 2]

        for k in [100, 101, 44, 40]:
            inst_k = {
                'graph': 'Gamma3',
                'm': d0['m'], 'no': d0['no'], 'k': d0['k'],
                'E': d0['E'], 'mate': mate0, 'k_orbits': k_orbits0,
            }
            inst_k_path = os.path.join(tmp_dir, f"gamma3_k{k}_inst.json")
            prefix_k_path = os.path.join(tmp_dir, f"gamma3_k{k}_prefix.json")
            with open(inst_k_path, "w") as f:
                json.dump(inst_k, f)
            with open(prefix_k_path, "w") as f:
                json.dump(Q0[:k], f)

            cmd = [
                "nice", "-n", "10",
                "caffeinate", "-i",
                bin_path,
                "--input-json", inst_k_path,
                "--fixed-prefix", prefix_k_path,
                "--mode", "solve",
                "--timeout", "30.0"
            ]
            t_solve = time.time()
            res = subprocess.run(cmd, capture_output=True, text=True)
            elapsed = time.time() - t_solve
            if res.returncode != 0:
                print(f"  [-] ERROR: Prefix completion k={k} failed: {res.stderr}", file=sys.stderr)
                sys.exit(1)
            out = json.loads(res.stdout)
            if out.get("status") != "COMPLETED" or out.get("solutions_found") != 1:
                print(f"  [-] ERROR: Prefix completion k={k} returned status={out.get('status')}, solutions={out.get('solutions_found')}", file=sys.stderr)
                sys.exit(1)
            sol_Q = out.get("solution_Q", [])
            diffs = sum(1 for r in range(110) for c in range(110) if sol_Q[r][c] != Q0[r][c])
            if diffs != 0:
                print(f"  [-] ERROR: Prefix completion k={k} has {diffs} discrepancies against ground truth", file=sys.stderr)
                sys.exit(1)
            print(f"  [+] Prefix k={k:3d} PASSED: COMPLETED in {elapsed:.4f} s ({out.get('nodes_visited')} nodes, 0 diffs).")


def test_negative_controls():
    bin_path = ensure_binary()
    print("[*] Task 2.2: Checking negative control targets (kdeg3, r19, r18)...")

    # 1. Historical 300 s DFS baselines (strictly recorded as TIMEOUT)
    baselines = {
        "r19": {"nodes": 1136158, "timeout_s": 300.0, "status": "TIMEOUT", "max_depth": 12},
        "r18": {"nodes": 1791371, "timeout_s": 300.0, "status": "TIMEOUT", "max_depth": 12},
        "kdeg3": {"nodes": 1519211, "timeout_s": 300.0, "status": "TIMEOUT", "max_depth": 14},
    }
    print("  Historical 300 s DFS baseline records:")
    for target, info in baselines.items():
        print(f"    {target:6s}: {info['status']} ({info['nodes']:,} nodes visited, max depth {info['max_depth']})")

    # 2. Short smoke check on kdeg3 and r19 to verify zero false positives
    for target in ["kdeg3", "r19"]:
        cmd = [
            "nice", "-n", "10",
            "caffeinate", "-i",
            bin_path,
            "--graph-type", target,
            "--mode", "solve",
            "--timeout", "10.0"
        ]
        res = subprocess.run(cmd, capture_output=True, text=True)
        if res.returncode != 0:
            print(f"  [-] ERROR: Execution failed for {target}: {res.stderr}", file=sys.stderr)
            sys.exit(1)
        out = json.loads(res.stdout)
        if out["solutions_found"] != 0:
            print(f"  [-] ERROR: {target} found {out['solutions_found']} false solutions!", file=sys.stderr)
            sys.exit(1)
        if out["status"] not in ("TIMEOUT", "UNSAT"):
            print(f"  [-] ERROR: Unexpected status {out['status']} for {target}", file=sys.stderr)
            sys.exit(1)
        print(f"  [+] {target:6s} 10 s check passed: status={out['status']}, nodes={out['nodes_visited']:,}, solutions={out['solutions_found']}.")


def main():
    print("=" * 60)
    print(" z2_custom_search Controls & Soundness Verification Suite")
    print("=" * 60)
    test_positive_controls()
    test_negative_controls()
    print("=" * 60)
    print(" ALL CHECKS COMPLETED SUCCESSFULLY")
    print("=" * 60)


if __name__ == "__main__":
    main()
