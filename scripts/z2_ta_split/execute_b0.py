"""
Execution engine for Probe B0 (Requirement R2).
Runs Kissat 4.0.4 with --time=3600 at nice 19.
For any UNSAT outcome:
- Reruns with DRAT proof generation
- Runs drat-trim CNF PROOF -t 50000 -c CORE
- Confirms s VERIFIED and exit code 0
Logs results into b0_run_results.json and logs/.
"""

import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent))

from scripts.z2_ta_split.constants import SCRATCH_DIR
from scripts.z2_ta_split.solver_runner import (
    KISSAT_BIN,
    DRAT_TRIM_BIN,
    check_disk_space,
    wait_for_concurrency_slot,
)

B0_DIR = SCRATCH_DIR / "b0"
LOGS_DIR = SCRATCH_DIR / "logs"
PROOFS_DIR = SCRATCH_DIR / "proofs"
RESULTS_FILE = SCRATCH_DIR / "b0_run_results.json"


def parse_kissat_output(stdout: str, returncode: int) -> dict:
    if "s UNSATISFIABLE" in stdout:
        status = "UNSAT"
    elif "s SATISFIABLE" in stdout:
        status = "SAT"
    elif "s UNKNOWN" in stdout or returncode == 0:
        status = "TIMEOUT"
    else:
        status = f"EXIT_{returncode}"

    conflicts = 0
    decisions = 0
    propagations = 0
    process_time = 0.0

    for line in stdout.splitlines():
        if "conflicts:" in line:
            m = re.search(r"conflicts:\s+(\d+)", line)
            if m:
                conflicts = int(m.group(1))
        elif "decisions:" in line:
            m = re.search(r"decisions:\s+(\d+)", line)
            if m:
                decisions = int(m.group(1))
        elif "propagations:" in line:
            m = re.search(r"propagations:\s+(\d+)", line)
            if m:
                propagations = int(m.group(1))
        elif "process-time:" in line:
            m = re.search(r"process-time:\s+([\d\.]+)\s+seconds", line)
            if m:
                process_time = float(m.group(1))

    return {
        "status": status,
        "exit_code": returncode,
        "conflicts": conflicts,
        "decisions": decisions,
        "propagations": propagations,
        "process_time_sec": process_time,
    }


def run_single_b0(r: int, time_limit: int = 3600) -> dict:
    check_disk_space(6.0)
    wait_for_concurrency_slot(max_total=3)

    cnf_path = B0_DIR / f"Z2K2_r{r:02d}_b0.cnf"
    assert cnf_path.exists(), f"Missing {cnf_path}"

    log_path = LOGS_DIR / f"kissat_r{r:02d}_b0.log"
    LOGS_DIR.mkdir(parents=True, exist_ok=True)

    cmd = ["nice", "-n19", KISSAT_BIN, f"--time={time_limit}", str(cnf_path)]
    print(f"[{time.strftime('%X')}] Starting r{r:02d} with limit {time_limit}s...")
    t0 = time.time()
    with open(log_path, "w") as log_f:
        p = subprocess.run(cmd, stdout=log_f, stderr=subprocess.STDOUT, text=True)
    wall_time = time.time() - t0

    with open(log_path, "r") as log_f:
        stdout = log_f.read()

    info = parse_kissat_output(stdout, p.returncode)
    info["wall_time_sec"] = wall_time
    info["r"] = r
    info["cnf"] = str(cnf_path)
    info["log"] = str(log_path)
    info["drat_verified"] = False
    info["core_clauses"] = 0

    print(f"[{time.strftime('%X')}] Finished r{r:02d}: Status={info['status']}, Wall={wall_time:.1f}s, Conflicts={info['conflicts']}, Decisions={info['decisions']}")

    # If UNSAT, rerun with proof and verify
    if info["status"] == "UNSAT":
        print(f"r{r:02d} is UNSAT! Generating DRAT proof and running drat-trim...")
        proof_path = PROOFS_DIR / f"r{r:02d}_b0.drat"
        core_path = PROOFS_DIR / f"r{r:02d}_b0.core"
        PROOFS_DIR.mkdir(parents=True, exist_ok=True)

        proof_log = LOGS_DIR / f"kissat_proof_r{r:02d}_b0.log"
        cmd_proof = ["nice", "-n19", KISSAT_BIN, f"--time={time_limit}", str(cnf_path), str(proof_path)]
        with open(proof_log, "w") as log_f:
            subprocess.run(cmd_proof, stdout=log_f, stderr=subprocess.STDOUT, text=True)

        # Run drat-trim
        drat_log = LOGS_DIR / f"drat_trim_r{r:02d}_b0.log"
        cmd_drat = [DRAT_TRIM_BIN, str(cnf_path), str(proof_path), "-t", "50000", "-c", str(core_path)]
        t_drat0 = time.time()
        res_drat = subprocess.run(cmd_drat, capture_output=True, text=True)
        t_drat = time.time() - t_drat0
        with open(drat_log, "w") as log_f:
            log_f.write(res_drat.stdout)

        if "s VERIFIED" in res_drat.stdout and res_drat.returncode == 0:
            print(f"  r{r:02d} DRAT proof VERIFIED in {t_drat:.2f}s!")
            info["drat_verified"] = True
            info["drat_time_sec"] = t_drat
            # Count core clauses
            if core_path.exists():
                with open(core_path, "r") as cf:
                    core_lines = sum(1 for line in cf if line.strip() and not line.startswith("c") and not line.startswith("p"))
                info["core_clauses"] = core_lines
        else:
            print(f"  r{r:02d} DRAT verification FAILED! Return code {res_drat.returncode}")

    return info


def main():
    results = {}
    if RESULTS_FILE.exists():
        try:
            with open(RESULTS_FILE, "r") as f:
                results = json.load(f)
        except Exception:
            results = {}

    start_r = 0
    if len(sys.argv) > 1:
        types_to_run = [int(x) for x in sys.argv[1:]]
    else:
        types_to_run = list(range(8))

    for r in types_to_run:
        key = f"r{r:02d}"
        if key in results and results[key].get("status") in ["UNSAT", "TIMEOUT"]:
            print(f"Skipping already completed r{r:02d} (Status={results[key]['status']})")
            continue
        info = run_single_b0(r)
        results[key] = info
        with open(RESULTS_FILE, "w") as f:
            json.dump(results, f, indent=2)

    print("=== PROBE B0 EXECUTION BATCH COMPLETE ===")


if __name__ == "__main__":
    main()
