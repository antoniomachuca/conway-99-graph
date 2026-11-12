#!/usr/bin/env python3
"""Timing probe: cube 0 and cube 1 of each of the 12 level-3 hZ2 subcases.

Four CaDiCaL workers, 60s solve cap, then drat-trim.  Writes
proofs/z2_cubes_level3/probe24.log as each cube finishes.

A cube is PROVED at CNF scope only when the solver log contains
`s UNSATISFIABLE` and drat-trim prints `s VERIFIED`.  Those lines are
copied into the log and into probe24/verdicts/.  hZ2 stays PENDING.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import Any, Dict, List, Optional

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
PROOFS_DIR = REPO_ROOT / "proofs" / "z2_cubes_level3"
WORKERS = 4
EXPECTED = 24

_log_lock = threading.Lock()


def find_base_cnf(case_id: str) -> Path:
    for directory in BASE_CNF_DIRS:
        path = directory / f"{case_id}.cnf"
        if path.exists():
            return path
    raise FileNotFoundError(f"Base CNF for {case_id} not found")


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        while chunk := handle.read(1024 * 1024):
            digest.update(chunk)
    return digest.hexdigest()


def status_line(text: str, prefix: str) -> Optional[str]:
    for line in text.splitlines():
        stripped = line.strip()
        if stripped.startswith(prefix):
            return stripped
    return None


def log_line(handle, text: str) -> None:
    with _log_lock:
        handle.write(text + "\n")
        handle.flush()
        print(text, flush=True)


def build_cnf(base: Path, units: List[int], dest: Path) -> None:
    with base.open("r", encoding="ascii") as src, dest.open("w", encoding="ascii") as out:
        header = src.readline().split()
        nvars = int(header[2])
        nclauses = int(header[3]) + len(units)
        out.write(f"p cnf {nvars} {nclauses}\n")
        for line in src:
            out.write(line)
        for unit in units:
            out.write(f"{unit} 0\n")


def solve_one(cube: Dict[str, Any], out_dir: Path, solve_timeout: int, verify_timeout: int) -> Dict[str, Any]:
    case_id = cube["case_id"]
    cube_id = cube["cube_id"]
    units = list(cube["unit_literals"])
    result: Dict[str, Any] = {
        "case_id": case_id,
        "cube_id": cube_id,
        "units_count": len(units),
        "status": "FAILED",
        "classification": "EXPLORED",
        "solve_time": 0.0,
        "verify_time": 0.0,
        "solver_line": None,
        "drat_line": None,
        "cadical_returncode": None,
        "drat_returncode": None,
        "drat_sha256": None,
        "error": None,
    }
    tmp_cnf = Path(tempfile.mkstemp(suffix=".cnf")[1])
    tmp_drat = tmp_cnf.with_suffix(".drat")
    try:
        build_cnf(find_base_cnf(case_id), units, tmp_cnf)
        t0 = time.time()
        try:
            cadical = subprocess.run(
                [str(CADICAL_BIN), str(tmp_cnf), str(tmp_drat)],
                capture_output=True,
                text=True,
                timeout=solve_timeout,
            )
            result["solve_time"] = round(time.time() - t0, 3)
            result["cadical_returncode"] = cadical.returncode
            result["solver_line"] = status_line(cadical.stdout, "s ")
        except subprocess.TimeoutExpired:
            result["solve_time"] = round(time.time() - t0, 3)
            result["status"] = "TIMEOUT"
            result["error"] = f"cadical timeout {solve_timeout}s"
            return result

        if result["solver_line"] != "s UNSATISFIABLE" or cadical.returncode != 20:
            result["status"] = "SATISFIABLE" if cadical.returncode == 10 else "FAILED"
            result["error"] = f"cadical returncode {cadical.returncode} line {result['solver_line']}"
            return result

        t1 = time.time()
        try:
            trim = subprocess.run(
                [str(DRAT_TRIM_BIN), str(tmp_cnf), str(tmp_drat)],
                capture_output=True,
                text=True,
                timeout=verify_timeout,
            )
            result["verify_time"] = round(time.time() - t1, 3)
            result["drat_returncode"] = trim.returncode
            result["drat_line"] = status_line(trim.stdout, "s ")
        except subprocess.TimeoutExpired:
            result["verify_time"] = round(time.time() - t1, 3)
            result["status"] = "VERIFY_TIMEOUT"
            result["error"] = f"drat-trim timeout {verify_timeout}s"
            return result

        if trim.returncode == 0 and result["drat_line"] == "s VERIFIED":
            result["status"] = "PROVED"
            result["classification"] = "PROVED at CNF scope"
            verdict_dir = out_dir / "verdicts"
            drat_dir = out_dir / "drat"
            verdict_dir.mkdir(parents=True, exist_ok=True)
            drat_dir.mkdir(parents=True, exist_ok=True)
            tag = f"{case_id}_cube_{cube_id:04d}"
            saved = drat_dir / f"{tag}.drat"
            saved.write_bytes(tmp_drat.read_bytes())
            result["drat_sha256"] = sha256_file(saved)
            (verdict_dir / f"{tag}.txt").write_text(
                f"{result['solver_line']}\n{result['drat_line']}\n"
                f"solve_s {result['solve_time']}\nverify_s {result['verify_time']}\n"
                f"drat_sha256 {result['drat_sha256']}\n",
                encoding="utf-8",
            )
        else:
            result["status"] = "FAILED"
            result["error"] = f"drat-trim rc={trim.returncode} line {result['drat_line']}"
    except Exception as exc:
        result["error"] = str(exc)
        result["status"] = "FAILED"
    finally:
        tmp_cnf.unlink(missing_ok=True)
        tmp_drat.unlink(missing_ok=True)
    return result


def select_cubes() -> List[Dict[str, Any]]:
    chosen = [cube for cube in iter_level3_cubes() if cube["cube_id"] in (0, 1)]
    chosen.sort(key=lambda cube: (cube["global_id"], cube["cube_id"]))
    return chosen


def write_manifest(path: Path, handle_payload: Dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(handle_payload, indent=2) + "\n", encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description="Time cube 0 and cube 1 of the 12 level-3 subcases")
    parser.add_argument("--timeout", type=int, default=60, help="CaDiCaL and drat-trim cap in seconds")
    parser.add_argument("--workers", type=int, default=WORKERS)
    parser.add_argument("--log", type=Path, default=PROOFS_DIR / "probe24.log")
    parser.add_argument("--out-dir", type=Path, default=None)
    args = parser.parse_args()
    if args.timeout <= 0:
        raise SystemExit("--timeout must be positive")
    out_dir = args.out_dir if args.out_dir is not None else PROOFS_DIR / f"probe24_t{args.timeout}"
    if args.log == PROOFS_DIR / "probe24.log" and args.timeout != 60:
        args.log = PROOFS_DIR / f"probe24_t{args.timeout}.log"
    manifest_path = out_dir / "manifest_probe24.json"
    out_dir.mkdir(parents=True, exist_ok=True)
    cubes = select_cubes()
    log = args.log.open("w", encoding="utf-8")
    log_line(log, "Level-3 positive-class probe: cube 0 and cube 1 of each of the 12 subcases.")
    log_line(log, f"Total cubes selected: {len(cubes)} (Expected: {EXPECTED})")
    log_line(log, f"Launching pool with {args.workers} worker threads on Mac. Solve timeout {args.timeout}s.")
    log_line(log, "hZ2 remains PENDING. A proved line below is one cube CNF, not the hypothesis.")
    log_line(log, "")
    if len(cubes) != EXPECTED:
        log_line(log, f"Abort: expected {EXPECTED} cubes, found {len(cubes)}.")
        log.close()
        raise SystemExit(1)

    results: List[Dict[str, Any]] = []
    proved = 0
    started = time.time()

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as executor:
        futures = {
            executor.submit(solve_one, cube, out_dir, args.timeout, args.timeout): cube
            for cube in cubes
        }
        for future in concurrent.futures.as_completed(futures):
            cube = futures[future]
            try:
                result = future.result()
            except Exception as exc:
                result = {
                    "case_id": cube["case_id"],
                    "cube_id": cube["cube_id"],
                    "status": "EXCEPTION",
                    "classification": "EXPLORED",
                    "solve_time": 0.0,
                    "verify_time": 0.0,
                    "solver_line": None,
                    "drat_line": None,
                    "error": str(exc),
                }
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
                f"[{len(results)}/{EXPECTED}] {mark} {result['case_id']} cube {result['cube_id']:4d} | "
                f"Solve: {result.get('solve_time', 0):.2f}s | Verify: {result.get('verify_time', 0):.2f}s | "
                f"{solver} | {drat} | Total Proved: {proved} ({elapsed}s elapsed)",
            )
            write_manifest(
                manifest_path,
                {
                    "description": "Probe of level-3 cube 0 and cube 1, 12 subcases",
                    "classification": "EXPLORED",
                    "hZ2": "PENDING",
                    "solve_timeout_s": args.timeout,
                    "workers": args.workers,
                    "total_cubes": EXPECTED,
                    "completed": len(results),
                    "proved_at_cnf_scope": proved,
                    "results": results,
                }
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
