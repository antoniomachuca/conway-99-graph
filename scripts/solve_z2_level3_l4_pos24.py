#!/usr/bin/env python3
"""Probe the first named-partner child of y4 under level-3 cubes 0 and 1.

Units are the level-3 cube plus one positive literal, pv(y4, partners[0]).
The all-false y4 literals are not added.  Closed level-3 ids are rejected.
A PROVED line is this child CNF only.  hZ2 stays PENDING.

Log: proofs/z2_cubes_level3/probe_l4_pos24.log
"""

from __future__ import annotations

import concurrent.futures
import importlib.util
import json
import subprocess
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
WORKTREE_ROOT = REPO_ROOT / ".worktrees" / "hz2-cubes"
if str(WORKTREE_ROOT) not in sys.path:
    sys.path.insert(0, str(WORKTREE_ROOT))

from scripts.export_z2_cubes_level3 import (
    iter_level4_allneg_probe,
    level3_cube_is_closed,
)
from scripts.export_z2_cubes12 import pv

_solver_path = REPO_ROOT / "scripts" / "solve_z2_level3_probe24.py"
_solver_spec = importlib.util.spec_from_file_location("solve_z2_level3_probe24", _solver_path)
if _solver_spec is None or _solver_spec.loader is None:
    raise RuntimeError(f"cannot load {_solver_path}")
_solver = importlib.util.module_from_spec(_solver_spec)
_solver_spec.loader.exec_module(_solver)
log_line = _solver.log_line
solve_one = _solver.solve_one

PROOFS_DIR = REPO_ROOT / "proofs" / "z2_cubes_level3"
LOG_PATH = PROOFS_DIR / "probe_l4_pos24.log"
OUT_DIR = PROOFS_DIR / "probe_l4_pos24"
MANIFEST_PATH = OUT_DIR / "manifest_l4_pos24.json"
SOLVE_TIMEOUT = 120
WORKERS = 4
EXPECTED = 24


def solvers_already_running() -> list[str]:
    proc = subprocess.run(
        ["ps", "-ax", "-o", "pid=,command="],
        capture_output=True,
        text=True,
        check=False,
    )
    hits = []
    for line in proc.stdout.splitlines():
        if "cadical" in line or "drat-trim" in line:
            hits.append(line.strip())
    return hits


def build_jobs() -> list[dict]:
    """First positive y4 partner under cube 0 and cube 1 of each open subcase."""
    rows = iter_level4_allneg_probe()
    if len(rows) != EXPECTED:
        raise SystemExit(f"expected {EXPECTED} parents, found {len(rows)}")
    jobs = []
    seen = set()
    for row in rows:
        cube_id = row["parent_cube_id"]
        if cube_id not in (0, 1) or level3_cube_is_closed(cube_id):
            raise SystemExit(f"refusing closed or unexpected level-3 id {row['case_id']} {cube_id}")
        key = (row["case_id"], cube_id)
        if key in seen:
            raise SystemExit(f"duplicate parent {key}")
        seen.add(key)
        parent = list(row["parent_literals"])
        partners = list(row["partner_candidates"])
        if not partners:
            raise SystemExit(f"{key}: no partner candidates")
        y4 = row["y4"]
        partner = partners[0]
        lit = pv(y4, partner)
        if lit <= 0:
            raise SystemExit(f"{key}: partner literal {lit} is not positive")
        extras = row["unit_literals"][len(parent) :]
        if not extras or extras[0] != -lit or any(item >= 0 for item in extras):
            raise SystemExit(f"{key}: partner list does not match level4_allneg_child")
        if any(abs(item) == lit for item in parent):
            raise SystemExit(f"{key}: partner literal already set on the level-3 cube")
        units = parent + [lit]
        if len(units) != len(parent) + 1 or units[-1] != lit:
            raise SystemExit(f"{key}: unit shape")
        if any(item < 0 and abs(item) == lit for item in units):
            raise SystemExit(f"{key}: all-false literal was added")
        jobs.append(
            {
                "case_id": row["case_id"],
                "parent_cube_id": cube_id,
                "y4": y4,
                "partner": partner,
                "lit": lit,
                "n_partners": len(partners),
                "cube": {
                    "case_id": row["case_id"],
                    "cube_id": cube_id,
                    "unit_literals": units,
                },
            }
        )
    if len(jobs) != EXPECTED:
        raise SystemExit(f"expected {EXPECTED} jobs, built {len(jobs)}")
    return jobs


def main() -> None:
    running = solvers_already_running()
    if running:
        print("Refusing to start: a solver is already running.", flush=True)
        for line in running:
            print(line, flush=True)
        raise SystemExit(1)

    jobs = build_jobs()
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    log = LOG_PATH.open("w", encoding="utf-8")
    log_line(log, "Level-4 named-partner probe: first partner of y4, under level-3 cube 0 and cube 1.")
    log_line(log, "Units: the level-3 cube plus +pv(y4, partners[0]). All-false y4 literals are not added.")
    log_line(log, "Closed level-3 ids are rejected. The 24 all-false y4 children are not rerun.")
    log_line(log, "The 15108 remaining all-false y4 cubes are not in this run.")
    log_line(log, "The 15132 open level-3 cubes are not given a longer cap.")
    log_line(log, f"Total cubes selected: {len(jobs)} (Expected: {EXPECTED})")
    log_line(log, f"Launching pool with {WORKERS} worker threads on Mac. Solve timeout {SOLVE_TIMEOUT}s.")
    log_line(log, "hZ2 remains PENDING. A proved line is this named-partner child only.")
    log_line(log, "")

    results = []
    proved = 0
    timeouts = 0
    started = time.time()
    with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as executor:
        futures = {
            executor.submit(solve_one, job["cube"], OUT_DIR, SOLVE_TIMEOUT, SOLVE_TIMEOUT): job
            for job in jobs
        }
        for future in concurrent.futures.as_completed(futures):
            job = futures[future]
            result = future.result()
            result["y4"] = job["y4"]
            result["parent_cube_id"] = job["parent_cube_id"]
            result["partner"] = job["partner"]
            result["lit"] = job["lit"]
            result["n_partners"] = job["n_partners"]
            result["n_units"] = len(job["cube"]["unit_literals"])
            results.append(result)
            status = result.get("status", "FAILED")
            if status == "PROVED":
                proved += 1
                mark = "PROVED"
            else:
                mark = status
                if status == "TIMEOUT":
                    timeouts += 1
            elapsed = round(time.time() - started, 1)
            solver = result.get("solver_line") or "-"
            drat = result.get("drat_line") or "-"
            log_line(
                log,
                f"[{len(results)}/{EXPECTED}] {mark} {job['case_id']} "
                f"under cube {job['parent_cube_id']:4d} y4={job['y4']:<3} "
                f"p0={job['partner']:<3} lit={job['lit']} | "
                f"Solve: {result.get('solve_time', 0):.2f}s | Verify: {result.get('verify_time', 0):.2f}s | "
                f"{solver} | {drat} | Total Proved: {proved} ({elapsed}s elapsed)",
            )
            MANIFEST_PATH.write_text(
                json.dumps(
                    {
                        "description": "first named-partner child of y4 under level-3 cubes 0 and 1",
                        "classification": "EXPLORED",
                        "hZ2": "PENDING",
                        "units": "level-3 cube plus +pv(y4, partners[0])",
                        "excludes": "432 semi-negative, 12 outer all-negative, 24 all-false y4, 15108 remaining all-false y4",
                        "solve_timeout_s": SOLVE_TIMEOUT,
                        "workers": WORKERS,
                        "total_cubes": EXPECTED,
                        "completed": len(results),
                        "proved_at_cnf_scope": proved,
                        "timeouts": timeouts,
                        "results": results,
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )

    elapsed = round(time.time() - started, 1)
    log_line(log, "")
    log_line(
        log,
        f"Completed {len(results)}/{EXPECTED} in {elapsed}s. "
        f"Verified PROVED at CNF scope: {proved}/{EXPECTED}. Timeouts: {timeouts}/{EXPECTED}.",
    )
    log_line(log, "hZ2 remains PENDING.")
    log.close()


if __name__ == "__main__":
    main()
