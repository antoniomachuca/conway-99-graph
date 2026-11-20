#!/usr/bin/env python3
"""Run prefix completion benchmarks for k = 40, 30, 20, 10 on Gamma3.

Checks:
- Whether solution was found (status, solutions_found)
- Time taken (C++ elapsed and wall clock)
- Node count (nodes_visited)
- Quotient validity via check_system from scripts/z2_quotient_cnf.py
"""

import os
import sys
import json
import pickle
import subprocess
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SCRATCH_BASE = os.path.expanduser("~/conway_scratch/custom_search_20261101")
BIN_PATH = os.path.join(SCRATCH_BASE, "bin", "z2_search")
EXP_DIR = os.path.join(SCRATCH_BASE, "exp")
os.makedirs(EXP_DIR, exist_ok=True)

# Add scripts directory to path for check_system
WORKTREE_SCRIPTS = "/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes/scripts"
if WORKTREE_SCRIPTS not in sys.path:
    sys.path.insert(0, WORKTREE_SCRIPTS)

from z2_quotient_cnf import check_system


def run_completions():
    ctl_path = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"
    with open(ctl_path, "rb") as f:
        data = pickle.load(f)

    g3_records = [x for x in data if x.get("graph") == "Gamma3"]
    rec0 = g3_records[0]
    d = rec0['d']
    Q_true = rec0['Q']
    S_true = rec0['S']

    mate = [next(w for w in range(d['no']) if w != o and d['Mq'][o][w] == 2) for o in range(d['no'])]
    k_orbits = [o for o in range(d['no']) if Q_true[o][mate[o]] == 2]

    inst_json = {
        'graph': 'Gamma3',
        'm': d['m'],
        'no': d['no'],
        'k': d['k'],
        'E': d['E'],
        'mate': mate,
        'k_orbits': k_orbits,
    }
    inst_path = os.path.join(EXP_DIR, "gamma3_inst.json")
    with open(inst_path, "w") as f:
        json.dump(inst_json, f)

    results = {}

    for k in [40, 30, 20, 10]:
        print(f"[*] Running prefix completion for k = {k}...")
        prefix_path = os.path.join(EXP_DIR, f"gamma3_k{k}_prefix.json")
        with open(prefix_path, "w") as f:
            json.dump(Q_true[:k], f)

        # Timeout: 300.0 s for k = 10, 60.0 s for k >= 20
        timeout = 300.0 if k == 10 else 60.0

        cmd = [
            "nice", "-n", "10",
            "caffeinate", "-i",
            BIN_PATH,
            "--input-json", inst_path,
            "--fixed-prefix", prefix_path,
            "--mode", "solve",
            "--timeout", str(timeout)
        ]

        t0 = time.time()
        proc = subprocess.run(cmd, capture_output=True, text=True)
        wall_time = time.time() - t0

        if proc.returncode != 0:
            print(f"[-] Error executing k={k}: {proc.stderr}", file=sys.stderr)
            continue

        out = json.loads(proc.stdout)
        status = out.get("status")
        nodes = out.get("nodes_visited")
        solutions = out.get("solutions_found")
        cpp_time = out.get("elapsed_seconds", 0.0)

        # Check quotient validity if a solution was returned
        validity = None
        if solutions > 0 and "solution_Q" in out:
            sol_Q = out["solution_Q"]
            errs = check_system(d, sol_Q, S_true)
            diffs = sum(1 for r in range(d['no']) for c in range(d['no']) if sol_Q[r][c] != Q_true[r][c])
            validity = {
                "check_system_errors": errs,
                "diffs_from_ground_truth": diffs,
                "is_valid": len(errs) == 0 and diffs == 0
            }

        results[k] = {
            "k": k,
            "status": status,
            "solutions_found": solutions,
            "nodes_visited": nodes,
            "cpp_time_s": cpp_time,
            "wall_time_s": wall_time,
            "timeout_s": timeout,
            "validity": validity
        }

        print(f"    k = {k:2d}: status = {status}, solutions = {solutions}, nodes = {nodes:,}, time = {cpp_time:.4f} s (wall = {wall_time:.4f} s)")
        if validity:
            print(f"         validity: check_system errors = {validity['check_system_errors']}, diffs = {validity['diffs_from_ground_truth']}")

    out_file = os.path.join(EXP_DIR, "completion_benchmarks.json")
    with open(out_file, "w") as f:
        json.dump(results, f, indent=2)
    print(f"[*] Results written to {out_file}")
    return results


if __name__ == "__main__":
    run_completions()
