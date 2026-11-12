#!/usr/bin/env python3
"""solve_z2_level3_batch432.py: Parallel solver & DRAT certifier for the 432 semi-negative Level-3 cubes on Mac.

Runs with 4 parallel worker threads:
- CaDiCaL solving with DRAT logging
- drat-trim formal proof verification
- Generates manifest with checksums and verification times
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT = Path(__file__).resolve().parents[1]
WORKTREE_ROOT = REPO_ROOT / ".worktrees" / "hz2-cubes"
if str(WORKTREE_ROOT) not in sys.path:
    sys.path.insert(0, str(WORKTREE_ROOT))

from scripts.export_z2_cubes_level3 import iter_level3_cubes

BASE_CNF_DIRS = [
    REPO_ROOT / "scratch" / "hz2_worktree_archive_20261018" / "feat-hz2-certificates-scratch" / "trackA_20261018" / "z2b_export",
    REPO_ROOT / "instances" / "z2_cubes12" / "base",
]

CADICAL_BIN = REPO_ROOT / "cadical"
DRAT_TRIM_BIN = REPO_ROOT / "drat-trim" / "drat-trim"
OUT_DIR = REPO_ROOT / "proofs" / "z2_cubes_level3" / "batch432"
MANIFEST_FILE = OUT_DIR / "manifest_batch432.json"


def find_base_cnf(case_id: str) -> Path:
    for d in BASE_CNF_DIRS:
        p = d / f"{case_id}.cnf"
        if p.exists():
            return p
    raise FileNotFoundError(f"Base CNF for {case_id} not found in {BASE_CNF_DIRS}")


def solve_and_verify_cube(cube_info: Dict[str, Any]) -> Dict[str, Any]:
    case_id = cube_info["case_id"]
    cube_id = cube_info["cube_id"]
    units = cube_info["unit_literals"]
    base_cnf_path = find_base_cnf(case_id)

    res = {
        "case_id": case_id,
        "cube_id": cube_id,
        "units_count": len(units),
        "status": "FAILED",
        "solve_time": 0.0,
        "verify_time": 0.0,
        "cadical_unsat": False,
        "drat_verified": False,
        "error": None,
    }

    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        tmp_cnf = Path(f.name)
        with open(base_cnf_path, "r") as bf:
            header = bf.readline()
            parts = header.split()
            num_vars = int(parts[2])
            num_clauses = int(parts[3]) + len(units)
            f.write(f"p cnf {num_vars} {num_clauses}\n")
            for line in bf:
                f.write(line)
        for u in units:
            f.write(f"{u} 0\n")

    tmp_drat = tmp_cnf.with_suffix(".drat")

    try:
        t0 = time.time()
        p_cadical = subprocess.run(
            [str(CADICAL_BIN), str(tmp_cnf), str(tmp_drat)],
            capture_output=True,
            text=True,
            timeout=60,
        )
        t1 = time.time()
        res["solve_time"] = round(t1 - t0, 3)

        if p_cadical.returncode == 20:
            res["cadical_unsat"] = True

            t2 = time.time()
            p_trim = subprocess.run(
                [str(DRAT_TRIM_BIN), str(tmp_cnf), str(tmp_drat)],
                capture_output=True,
                text=True,
                timeout=60,
            )
            t3 = time.time()
            res["verify_time"] = round(t3 - t2, 3)

            if p_trim.returncode == 0 and "s VERIFIED" in p_trim.stdout:
                res["drat_verified"] = True
                res["status"] = "PROVED"
            else:
                res["error"] = f"drat-trim failed rc={p_trim.returncode}"
        else:
            res["error"] = f"cadical returncode {p_cadical.returncode}"

    except Exception as e:
        res["error"] = str(e)
    finally:
        if tmp_cnf.exists():
            tmp_cnf.unlink()
        if tmp_drat.exists():
            tmp_drat.unlink()

    return res


def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    print("Collecting the 432 semi-negative cubes...", flush=True)

    # Filter exactly cube_id = 36 * j for j in 1..36
    target_cube_ids = {36 * j for j in range(1, 37)}
    selected_cubes = []

    for c in iter_level3_cubes():
        if c["cube_id"] in target_cube_ids:
            selected_cubes.append(c)

    print(f"Total cubes selected: {len(selected_cubes)} (Expected: 432)", flush=True)

    results = []
    t_start_total = time.time()
    solved_count = 0

    print("Launching pool with 4 worker threads on Mac...\n", flush=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as executor:
        future_map = {
            executor.submit(solve_and_verify_cube, cube): cube
            for cube in selected_cubes
        }

        for future in concurrent.futures.as_completed(future_map):
            cube = future_map[future]
            try:
                res = future.result()
            except Exception as e:
                res = {"case_id": cube["case_id"], "cube_id": cube["cube_id"], "status": "EXCEPTION", "error": str(e)}

            results.append(res)
            if res.get("status") == "PROVED":
                solved_count += 1
                status_icon = "✅"
            else:
                status_icon = "❌"

            elapsed = round(time.time() - t_start_total, 1)
            print(
                f"[{len(results)}/432] {status_icon} {res['case_id']} cube {res['cube_id']:4d} | "
                f"Solve: {res.get('solve_time', 0):.2f}s | Verify: {res.get('verify_time', 0):.2f}s | "
                f"Total Proved: {solved_count} ({elapsed}s elapsed)",
                flush=True,
            )

            # Periodic manifest write
            if len(results) % 20 == 0 or len(results) == len(selected_cubes):
                with open(MANIFEST_FILE, "w") as mf:
                    json.dump(
                        {
                            "description": "Batch 432 Level-3 semi-negative cubes solved and drat-trim verified",
                            "total_cubes": len(selected_cubes),
                            "completed": len(results),
                            "proved": solved_count,
                            "results": results,
                        },
                        mf,
                        indent=2,
                    )

    t_total = round(time.time() - t_start_total, 1)
    print(f"\nCompleted {len(results)}/432 in {t_total}s. Verified PROVED: {solved_count}/432.", flush=True)


if __name__ == "__main__":
    main()
