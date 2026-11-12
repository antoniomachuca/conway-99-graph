#!/usr/bin/env python3
"""retry_z2_level3_batch432.py: rerun the timed-out Level-3 semi-negative cubes.

Reads the batch432 manifest, selects every entry whose status is not PROVED,
and retries it sequentially with a larger timeout, keeping the DRAT certificate
verification step.
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.solve_z2_level3_batch432 import (
    CADICAL_BIN,
    DRAT_TRIM_BIN,
    MANIFEST_FILE,
    OUT_DIR,
    find_base_cnf,
)
from scripts.export_z2_cubes_level3 import iter_level3_cubes

SOLVE_TIMEOUT = 1800
VERIFY_TIMEOUT = 1800
RETRY_MANIFEST = OUT_DIR / "manifest_batch432_retry.json"


def build_cnf(base_cnf_path: Path, units: List[int], dst: Path) -> None:
    with open(base_cnf_path, "r") as bf, open(dst, "w") as f:
        header = bf.readline().split()
        num_vars = int(header[2])
        num_clauses = int(header[3]) + len(units)
        f.write(f"p cnf {num_vars} {num_clauses}\n")
        for line in bf:
            f.write(line)
        for u in units:
            f.write(f"{u} 0\n")


def solve_one(cube: Dict[str, Any]) -> Dict[str, Any]:
    case_id = cube["case_id"]
    cube_id = cube["cube_id"]
    units = cube["unit_literals"]
    res: Dict[str, Any] = {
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
    tmp_cnf = Path(tempfile.mkstemp(suffix=".cnf")[1])
    tmp_drat = tmp_cnf.with_suffix(".drat")
    try:
        build_cnf(find_base_cnf(case_id), units, tmp_cnf)
        t0 = time.time()
        p_cadical = subprocess.run(
            [str(CADICAL_BIN), str(tmp_cnf), str(tmp_drat)],
            capture_output=True,
            text=True,
            timeout=SOLVE_TIMEOUT,
        )
        res["solve_time"] = round(time.time() - t0, 3)
        if p_cadical.returncode != 20:
            res["error"] = f"cadical returncode {p_cadical.returncode}"
            return res
        res["cadical_unsat"] = True
        t1 = time.time()
        p_trim = subprocess.run(
            [str(DRAT_TRIM_BIN), str(tmp_cnf), str(tmp_drat)],
            capture_output=True,
            text=True,
            timeout=VERIFY_TIMEOUT,
        )
        res["verify_time"] = round(time.time() - t1, 3)
        if p_trim.returncode == 0 and "s VERIFIED" in p_trim.stdout:
            res["drat_verified"] = True
            res["status"] = "PROVED"
        else:
            res["error"] = f"drat-trim failed rc={p_trim.returncode}"
    except Exception as e:
        res["error"] = str(e)
    finally:
        tmp_cnf.unlink(missing_ok=True)
        tmp_drat.unlink(missing_ok=True)
    return res


def main() -> None:
    manifest = json.load(open(MANIFEST_FILE))
    targets = {
        (r["case_id"], r["cube_id"])
        for r in manifest["results"]
        if r["status"] != "PROVED"
    }
    cubes = [c for c in iter_level3_cubes() if (c["case_id"], c["cube_id"]) in targets]
    print(f"Retrying {len(cubes)} cubes, solve timeout {SOLVE_TIMEOUT}s, sequential", flush=True)

    results = []
    for i, cube in enumerate(cubes, 1):
        res = solve_one(cube)
        results.append(res)
        print(
            f"[{i}/{len(cubes)}] {res['status']} {res['case_id']} cube {res['cube_id']} | "
            f"solve {res['solve_time']}s | verify {res['verify_time']}s | error {res['error']}",
            flush=True,
        )
        json.dump(
            {
                "description": "Retry of timed-out batch432 cubes with larger timeout",
                "solve_timeout": SOLVE_TIMEOUT,
                "total_cubes": len(cubes),
                "completed": len(results),
                "proved": sum(r["status"] == "PROVED" for r in results),
                "results": results,
            },
            open(RETRY_MANIFEST, "w"),
            indent=2,
        )


if __name__ == "__main__":
    main()
