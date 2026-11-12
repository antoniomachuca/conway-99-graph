#!/usr/bin/env python3
"""Probe the y4 all-negative child under level-3 cubes 0 and 1.

Does not rebuild the 432 semi-negative leaves or the 12 outer all-negative
leaves.  A PROVED line is one child CNF only.  The positive y4 siblings stay
open, and hZ2 stays PENDING.

Log: proofs/z2_cubes_level3/probe_l4_allneg24.log
"""

from __future__ import annotations

import concurrent.futures
import importlib.util
import json
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
WORKTREE_ROOT = REPO_ROOT / ".worktrees" / "hz2-cubes"
if str(WORKTREE_ROOT) not in sys.path:
    sys.path.insert(0, str(WORKTREE_ROOT))

from scripts.export_z2_cubes_level3 import iter_level4_allneg_probe

_solver_path = REPO_ROOT / "scripts" / "solve_z2_level3_probe24.py"
_solver_spec = importlib.util.spec_from_file_location("solve_z2_level3_probe24", _solver_path)
if _solver_spec is None or _solver_spec.loader is None:
    raise RuntimeError(f"cannot load {_solver_path}")
_solver = importlib.util.module_from_spec(_solver_spec)
_solver_spec.loader.exec_module(_solver)
log_line = _solver.log_line
solve_one = _solver.solve_one

PROOFS_DIR = REPO_ROOT / "proofs" / "z2_cubes_level3"
LOG_PATH = PROOFS_DIR / "probe_l4_allneg24.log"
OUT_DIR = PROOFS_DIR / "probe_l4_allneg24"
MANIFEST_PATH = OUT_DIR / "manifest_l4_allneg24.json"
SOLVE_TIMEOUT = 60
WORKERS = 4
EXPECTED = 24


def main() -> None:
    rows = iter_level4_allneg_probe()
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    log = LOG_PATH.open("w", encoding="utf-8")
    log_line(log, "Level-4 all-negative probe: y4 has no partner, under level-3 cube 0 and cube 1.")
    log_line(log, "The 432 semi-negative cubes and the 12 outer all-negative cubes are not in this run.")
    log_line(log, f"Total cubes selected: {len(rows)} (Expected: {EXPECTED})")
    log_line(log, f"Launching pool with {WORKERS} worker threads on Mac. Solve timeout {SOLVE_TIMEOUT}s.")
    log_line(log, "hZ2 remains PENDING. A proved line is this child only, not its positive y4 siblings.")
    log_line(log, "")
    if len(rows) != EXPECTED:
        log_line(log, f"Abort: expected {EXPECTED} cubes, found {len(rows)}.")
        log.close()
        raise SystemExit(1)

    jobs = []
    for row in rows:
        jobs.append(
            (
                row,
                {
                    "case_id": row["case_id"],
                    "cube_id": row["parent_cube_id"],
                    "unit_literals": row["unit_literals"],
                },
            )
        )

    results = []
    proved = 0
    started = time.time()
    with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as executor:
        futures = {
            executor.submit(solve_one, cube, OUT_DIR, SOLVE_TIMEOUT, SOLVE_TIMEOUT): row
            for row, cube in jobs
        }
        for future in concurrent.futures.as_completed(futures):
            row = futures[future]
            result = future.result()
            result["y4"] = row["y4"]
            result["parent_cube_id"] = row["parent_cube_id"]
            result["n_units"] = len(row["unit_literals"])
            results.append(result)
            if result.get("status") == "PROVED":
                proved += 1
                mark = "PROVED"
            else:
                mark = result.get("status", "FAILED")
            elapsed = round(time.time() - started, 1)
            solver = result.get("solver_line") or "-"
            drat = result.get("drat_line") or "-"
            log_line(
                log,
                f"[{len(results)}/{EXPECTED}] {mark} {row['case_id']} "
                f"under cube {row['parent_cube_id']:4d} y4={row['y4']:<3} | "
                f"Solve: {result.get('solve_time', 0):.2f}s | Verify: {result.get('verify_time', 0):.2f}s | "
                f"{solver} | {drat} | Total Proved: {proved} ({elapsed}s elapsed)",
            )
            MANIFEST_PATH.write_text(
                json.dumps(
                    {
                        "description": "y4 all-negative children of level-3 cubes 0 and 1",
                        "classification": "EXPLORED",
                        "hZ2": "PENDING",
                        "excludes": "432 semi-negative level-3 cubes and 12 outer all-negative cubes",
                        "solve_timeout_s": SOLVE_TIMEOUT,
                        "workers": WORKERS,
                        "total_cubes": EXPECTED,
                        "completed": len(results),
                        "proved_at_cnf_scope": proved,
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
        f"Verified PROVED at CNF scope: {proved}/{EXPECTED}.",
    )
    log_line(log, "hZ2 remains PENDING.")
    log.close()


if __name__ == "__main__":
    main()
