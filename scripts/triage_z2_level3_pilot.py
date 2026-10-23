#!/usr/bin/env python3
"""Pilot CaDiCaL timing for the first level-3 hZ2 cubes.

Builds each cube CNF as the subcase base file plus the cube's unit clauses,
then runs CaDiCaL with a wall-clock limit.  The default limit is 2 seconds
and the default sample is the first 50 cubes in `remainingSubcases10` order.

A solver line `s UNSATISFIABLE` without `drat-trim` is EXPLORED, not PROVED.
This script does not write DRAT and does not claim hZ2.

Heavy runs belong on omarchy.  `--dry-run` prints the sample and exits.
"""

from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.export_z2_cubes12 import build_standalone_cnf, find_base_cnf
from scripts.export_z2_cubes_level3 import iter_level3_cubes

DEFAULT_OUT = REPO_ROOT / "proofs" / "z2_cubes_level3" / "pilot"
LOCAL_CADICAL = REPO_ROOT / "cadical"


def first_cubes(limit: int) -> List[Dict[str, Any]]:
    """First `limit` level-3 cubes in subcase order, then cube order."""
    if limit < 0:
        raise ValueError("limit must be non-negative")
    rows: List[Dict[str, Any]] = []
    for rec in iter_level3_cubes():
        if len(rows) >= limit:
            break
        rows.append(rec)
    return rows


def cadical_bin(explicit: Optional[Path]) -> Path:
    if explicit is not None:
        return explicit
    if LOCAL_CADICAL.is_file():
        return LOCAL_CADICAL
    found = shutil.which("cadical")
    if found:
        return Path(found)
    raise SystemExit("CaDiCaL not found. Pass --cadical, or install it on PATH.")


def solve_cube(
    base: Path,
    lits: Sequence[int],
    cadical: Path,
    timeout_s: float,
    work: Path,
) -> Dict[str, Any]:
    """Solve one cube CNF.  The CNF is removed before return."""
    cnf_path = work / "cube.cnf"
    build_standalone_cnf(base, lits, cnf_path)
    cmd = [str(cadical), "-q", str(cnf_path)]
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        wall = time.monotonic() - t0
        text = proc.stdout + "\n" + proc.stderr
        code = proc.returncode
    except subprocess.TimeoutExpired as exc:
        wall = time.monotonic() - t0
        out = exc.stdout or ""
        err = exc.stderr or ""
        if isinstance(out, bytes):
            out = out.decode("utf-8", "replace")
        if isinstance(err, bytes):
            err = err.decode("utf-8", "replace")
        text = out + "\n" + err
        code = 124
    finally:
        cnf_path.unlink(missing_ok=True)

    status = "UNKNOWN"
    if code == 20 or "s UNSATISFIABLE" in text:
        status = "UNSATISFIABLE"
    elif code == 10 or "s SATISFIABLE" in text:
        status = "SATISFIABLE"
    elif code == 124:
        status = "TIMEOUT"
    return {
        "status": status,
        "return_code": code,
        "wall_s": wall,
        "under_limit": wall < timeout_s and status in ("UNSATISFIABLE", "SATISFIABLE"),
        "classification": "EXPLORED",
    }


def run_pilot(
    *,
    limit: int,
    timeout_s: float,
    out_dir: Path,
    cadical: Path,
    base_dir: Optional[Path],
) -> Dict[str, Any]:
    rows = first_cubes(limit)
    out_dir.mkdir(parents=True, exist_ok=True)
    results: List[Dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="z2_l3_pilot_") as tmp:
        work = Path(tmp)
        for rec in rows:
            base = find_base_cnf(rec["case_id"], base_dir)
            solved = solve_cube(base, rec["unit_literals"], cadical, timeout_s, work)
            row = {
                "case_id": rec["case_id"],
                "cube_id": rec["cube_id"],
                "global_id": rec["global_id"],
                "n_units": len(rec["unit_literals"]),
                **solved,
            }
            results.append(row)
            print(
                f"{rec['case_id']} cube {rec['cube_id']:04d} "
                f"{solved['status']} wall {solved['wall_s']:.3f}s",
                flush=True,
            )
    solved_fast = sum(1 for row in results if row["under_limit"])
    report = {
        "classification": "EXPLORED",
        "claim": "Not a drat-trim certificate. hZ2 remains PENDING.",
        "limit": limit,
        "timeout_s": timeout_s,
        "solved_within_limit": solved_fast,
        "results": results,
    }
    dest = out_dir / "pilot_report.json"
    dest.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"wrote {dest}")
    print(f"{solved_fast}/{len(results)} cubes finished inside {timeout_s}s")
    return report


def main(argv: Optional[Sequence[str]] = None) -> None:
    parser = argparse.ArgumentParser(description="Time the first level-3 hZ2 cubes")
    parser.add_argument("--limit", type=int, default=50)
    parser.add_argument("--timeout", type=float, default=2.0)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT)
    parser.add_argument("--cadical", type=Path, default=None)
    parser.add_argument("--base-dir", type=Path, default=None)
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args(argv)

    rows = first_cubes(args.limit)
    if args.dry_run:
        for rec in rows:
            print(
                f"{rec['global_id']:05d} {rec['case_id']} "
                f"cube {rec['cube_id']:04d} units {len(rec['unit_literals'])}"
            )
        print(f"{len(rows)} cubes listed, no solver run")
        return

    run_pilot(
        limit=args.limit,
        timeout_s=args.timeout,
        out_dir=args.out_dir,
        cadical=cadical_bin(args.cadical),
        base_dir=args.base_dir,
    )


if __name__ == "__main__":
    main()
