#!/usr/bin/env python3
"""omarchy_worker.py: High-throughput 16-worker pool for Z2 cubes on omarchy."""

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

WORK_DIR = Path(os.path.expanduser("~/conway_kit/z2_cubes12"))
BASE_DIR = WORK_DIR / "base"
RUN_DIR = WORK_DIR / "run"
PROOF_DIR = WORK_DIR / "proofs"
LOG_DIR = WORK_DIR / "logs"
CADICAL_BIN = Path(os.path.expanduser("~/conway_kit/tools/cadical/build/cadical"))
DRAT_TRIM_BIN = Path(os.path.expanduser("~/conway_kit/tools/drat-trim/drat-trim"))

STATUS_FILE = WORK_DIR / "worker_status.json"
PROGRESS_LOG = WORK_DIR / "progress.log"


def log(msg: str):
    timestamp = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime())
    line = f"[{timestamp}] {msg}"
    print(line, flush=True)
    with open(PROGRESS_LOG, "a", encoding="utf-8") as f:
        f.write(line + "\n")


def compute_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1024 * 1024):
            h.update(chunk)
    return h.hexdigest()


def solve_task(task: dict) -> dict:
    subcase = task["subcase"]
    cube_idx = task["cube_idx"]
    cube_lits = task["cube_lits"]
    tag = f"{subcase}_cube_{cube_idx:02d}"

    base_cnf = BASE_DIR / f"{subcase}.cnf"
    if not base_cnf.exists():
        return {"tag": tag, "status": "ERROR", "error": f"Missing base CNF: {base_cnf}"}

    cnf_path = RUN_DIR / f"{tag}.cnf"
    drat_path = PROOF_DIR / f"{tag}.drat"
    core_path = PROOF_DIR / f"{tag}.core.cnf"
    solver_log = LOG_DIR / f"{tag}.solver.log"
    check_log = LOG_DIR / f"{tag}.check.log"

    # Build standalone CNF
    extra = len(cube_lits)
    with open(base_cnf, "r") as fin, open(cnf_path, "w") as fout:
        header_done = False
        for line in fin:
            if not header_done and line.startswith("p cnf "):
                parts = line.split()
                fout.write(f"p cnf {parts[2]} {int(parts[3]) + extra}\n")
                header_done = True
            else:
                fout.write(line)
        for lit in cube_lits:
            fout.write(f"{lit} 0\n")

    t0_solve = time.time()
    try:
        proc = subprocess.run(
            [str(CADICAL_BIN), "-q", "--binary=false", str(cnf_path), str(drat_path)],
            capture_output=True,
            text=True,
            timeout=task.get("timeout", 3600),
        )
        wall_time = time.time() - t0_solve
        ret = proc.returncode
        out = proc.stdout + "\n" + proc.stderr
    except subprocess.TimeoutExpired:
        wall_time = time.time() - t0_solve
        ret = 124
        out = "s UNKNOWN (timeout)"

    solver_log.write_text(out, encoding="utf-8")

    status = "UNKNOWN"
    verified = False
    core_clauses = 0

    if ret == 20:
        status = "UNSATISFIABLE"
        # Run drat-trim
        t0_audit = time.time()
        try:
            audit = subprocess.run(
                [str(DRAT_TRIM_BIN), str(cnf_path), str(drat_path), "-c", str(core_path)],
                capture_output=True,
                text=True,
                timeout=task.get("timeout", 3600),
            )
            audit_out = audit.stdout + "\n" + audit.stderr
            audit_rc = audit.returncode
            if "s VERIFIED" in audit.stdout and audit_rc == 0:
                verified = True
            for line in audit.stdout.splitlines():
                if "clauses in core" in line:
                    m = re.search(r"c\s+(\d+)\s+of", line)
                    if m:
                        core_clauses = int(m.group(1))
        except subprocess.TimeoutExpired:
            audit_out = "c drat-trim timed out"
            audit_rc = 124

        check_log.write_text(audit_out, encoding="utf-8")

    elif ret == 10:
        status = "SATISFIABLE"
        log(f"CRITICAL: {tag} returned SATISFIABLE! Model found!")

    # Clean CNF to save disk
    if cnf_path.exists():
        cnf_path.unlink()

    drat_sha = compute_sha256(drat_path) if drat_path.exists() else None
    core_sha = compute_sha256(core_path) if core_path.exists() else None

    res = {
        "tag": tag,
        "subcase": subcase,
        "cube_idx": cube_idx,
        "status": status,
        "verified": verified,
        "solve_time_s": wall_time,
        "core_clauses": core_clauses,
        "drat_sha256": drat_sha,
        "core_sha256": core_sha,
    }
    log(f"DONE: {tag} -> {status} (verified={verified}, core={core_clauses}, time={wall_time:.1f}s)")
    return res


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tasks-file", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=16)
    parser.add_argument("--timeout", type=int, default=3600)
    args = parser.parse_args()

    RUN_DIR.mkdir(parents=True, exist_ok=True)
    PROOF_DIR.mkdir(parents=True, exist_ok=True)
    LOG_DIR.mkdir(parents=True, exist_ok=True)

    with open(args.tasks_file, "r") as f:
        tasks = json.load(f)

    for t in tasks:
        t["timeout"] = args.timeout

    total = len(tasks)
    log(f"Starting omarchy worker pool: {total} tasks across {args.workers} workers...")

    results = []
    completed = 0
    t0_start = time.time()

    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as executor:
        futures = {executor.submit(solve_task, t): t["tag"] for t in tasks}
        for future in concurrent.futures.as_completed(futures):
            tag = futures[future]
            try:
                r = future.result()
                results.append(r)
                completed += 1
                if r["status"] == "SATISFIABLE":
                    log("EMERGENCY STOP: SAT found, cancelling pending futures.")
                    executor.shutdown(wait=False, cancel_futures=True)
                    break
            except Exception as e:
                log(f"ERROR on {tag}: {e}")
                results.append({"tag": tag, "status": "ERROR", "error": str(e)})

            # Update live status file
            with open(STATUS_FILE, "w") as f:
                json.dump({
                    "total": total,
                    "completed": completed,
                    "remaining": total - completed,
                    "elapsed_s": time.time() - t0_start,
                    "verified_unsat": sum(1 for x in results if x.get("verified")),
                    "results": results,
                }, f, indent=2)

    log(f"Pool finished. {completed}/{total} tasks processed in {time.time() - t0_start:.1f}s.")


if __name__ == "__main__":
    main()
