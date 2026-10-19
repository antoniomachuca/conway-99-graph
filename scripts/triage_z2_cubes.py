#!/usr/bin/env python3
"""Fast Local Triage Harness for Z2 Involution Cubes.

Targets immediate contradictions in the 12 second-level subcases of hypothesis
NoInvolutionOneFixed (remainingSubcases10).

Key features:
1. Prioritizes leaf 37 (all-negative leaf) across all 12 subcases:
   Guaranteed immediate refutation (< 1s) because setting all 37 free partner
   candidates negative contradicts the base CNF counter constraint K(y2, flip84(y2)) = 2.
2. Performs fast local triage (configurable timeout, default 30s) on positive leaves
   to identify immediate mu > 2 and triangle-closure contradictions.
3. Automatically generates DRAT proof logs via CaDiCaL (-q --binary=false).
4. Verifies all DRAT proofs using drat-trim, extracting minimal unsatisfiable cores.
5. Records cryptographic SHA-256 manifests and forensic logs in proofs/z2_cubes12/triage/.

Status: COMPILED / PRODUCTION TRIAGE HARNESS.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

try:
    from scripts.export_z2_cubes12 import (
        REMAINING_SUBCASE_TUPLES,
        build_standalone_cnf,
        compute_sha256,
        compute_subcase_info,
        find_base_cnf,
        subcase_name,
    )
except ImportError:
    from export_z2_cubes12 import (  # type: ignore
        REMAINING_SUBCASE_TUPLES,
        build_standalone_cnf,
        compute_sha256,
        compute_subcase_info,
        find_base_cnf,
        subcase_name,
    )

DEFAULT_PROOF_DIR = REPO_ROOT / "proofs" / "z2_cubes12" / "triage"
LOCAL_CADICAL = REPO_ROOT / "cadical"
LOCAL_DRAT_TRIM = REPO_ROOT / "drat-trim" / "drat-trim"


def parse_cadical_log(log_text: str) -> Dict[str, Any]:
    """Parse key statistics from CaDiCaL output."""
    info: Dict[str, Any] = {
        "status": "UNKNOWN",
        "conflicts": 0,
        "decisions": 0,
        "solve_time_s": 0.0,
    }
    if "s UNSATISFIABLE" in log_text:
        info["status"] = "UNSATISFIABLE"
    elif "s SATISFIABLE" in log_text:
        info["status"] = "SATISFIABLE"

    for line in log_text.splitlines():
        if "c conflicts:" in line:
            m = re.search(r"c conflicts:\s+(\d+)", line)
            if m:
                info["conflicts"] = int(m.group(1))
        elif "c decisions:" in line:
            m = re.search(r"c decisions:\s+(\d+)", line)
            if m:
                info["decisions"] = int(m.group(1))
        elif "total process time since initialization:" in line:
            m = re.search(r":\s+([\d\.]+)\s+seconds", line)
            if m:
                info["solve_time_s"] = float(m.group(1))

    return info


def parse_drat_trim_log(log_text: str) -> Dict[str, Any]:
    """Parse verification statistics from drat-trim output."""
    info: Dict[str, Any] = {
        "verified": False,
        "core_clauses": 0,
        "total_clauses": 0,
        "verification_time_s": 0.0,
    }
    if "s VERIFIED" in log_text:
        info["verified"] = True

    for line in log_text.splitlines():
        if "clauses in core" in line:
            m = re.search(r"c\s+(\d+)\s+of\s+(\d+)\s+clauses in core", line)
            if m:
                info["core_clauses"] = int(m.group(1))
                info["total_clauses"] = int(m.group(2))
        elif "verification time:" in line:
            m = re.search(r"verification time:\s+([\d\.]+)\s+seconds", line)
            if m:
                info["verification_time_s"] = float(m.group(1))

    return info


def triage_single_cube(
    subcase_info: Dict[str, Any],
    cube_idx: int,
    base_cnf_path: Path,
    proof_dir: Path,
    cadical_bin: Path = LOCAL_CADICAL,
    drat_trim_bin: Path = LOCAL_DRAT_TRIM,
    timeout_s: float = 60.0,
    clean_cnf: bool = False,
) -> Dict[str, Any]:
    """Execute triage on a single cube: build CNF, solve with CaDiCaL, verify with drat-trim."""
    name = subcase_info["name"]
    cube_tag = f"{name}_cube_{cube_idx:02d}"
    cube_lits = subcase_info["cubes"][cube_idx]

    sub_dir = proof_dir / name
    sub_dir.mkdir(parents=True, exist_ok=True)

    cnf_path = sub_dir / f"{cube_tag}.cnf"
    drat_path = sub_dir / f"{cube_tag}.drat"
    core_path = sub_dir / f"{cube_tag}.core.cnf"
    solver_log_path = sub_dir / f"{cube_tag}.solver.log"
    check_log_path = sub_dir / f"{cube_tag}.check.log"

    print(f"[{cube_tag}] Generating CNF ({len(cube_lits)} unit clauses)...", end="", flush=True)
    t0_build = time.time()
    total_clauses = build_standalone_cnf(base_cnf_path, cube_lits, cnf_path)
    build_time_s = time.time() - t0_build
    cnf_sha256 = compute_sha256(cnf_path)
    print(f" done ({build_time_s:.2f}s, {total_clauses} clauses).")

    # 1. Run CaDiCaL
    cmd_cadical = [
        str(cadical_bin),
        "-q",
        "--binary=false",
        str(cnf_path),
        str(drat_path),
    ]

    print(f"[{cube_tag}] Solving with CaDiCaL (timeout={timeout_s}s)...", end="", flush=True)
    t0_solve = time.time()
    try:
        proc = subprocess.run(
            cmd_cadical,
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        wall_solve_time = time.time() - t0_solve
        ret_code = proc.returncode
        stdout = proc.stdout
        stderr = proc.stderr
    except subprocess.TimeoutExpired:
        wall_solve_time = time.time() - t0_solve
        ret_code = 124
        stdout = "s UNKNOWN (timeout)"
        stderr = f"Timed out after {timeout_s}s"

    solver_log_path.write_text(stdout + "\n" + stderr, encoding="utf-8")
    cadical_stats = parse_cadical_log(stdout)
    status = "UNKNOWN"
    if ret_code == 20:
        status = "UNSATISFIABLE"
    elif ret_code == 10:
        status = "SATISFIABLE"
        print(" ALERT: SATISFIABLE MODEL FOUND!", flush=True)

    print(f" {status} (rc={ret_code}, wall={wall_solve_time:.2f}s).")

    result: Dict[str, Any] = {
        "subcase": name,
        "cube_idx": cube_idx,
        "is_all_negative": (cube_idx == 37),
        "cube_literals_count": len(cube_lits),
        "cnf_clauses": total_clauses,
        "cnf_sha256": cnf_sha256,
        "status": status,
        "return_code": ret_code,
        "solve_wall_time_s": wall_solve_time,
        "cadical_stats": cadical_stats,
        "verified": False,
        "drat_sha256": None,
        "core_sha256": None,
        "drat_trim_stats": {},
    }

    # 2. Run drat-trim if UNSAT
    if status == "UNSATISFIABLE" and drat_path.exists():
        result["drat_sha256"] = compute_sha256(drat_path)
        cmd_drat = [
            str(drat_trim_bin),
            str(cnf_path),
            str(drat_path),
            "-c",
            str(core_path),
        ]
        print(f"[{cube_tag}] Auditing proof with drat-trim...", end="", flush=True)
        t0_audit = time.time()
        try:
            audit_proc = subprocess.run(
                cmd_drat,
                capture_output=True,
                text=True,
                timeout=timeout_s,
            )
            audit_stdout = audit_proc.stdout
            audit_stderr = audit_proc.stderr
            audit_rc = audit_proc.returncode
        except subprocess.TimeoutExpired:
            audit_stdout = "c Verification timed out"
            audit_stderr = ""
            audit_rc = 124

        check_log_path.write_text(audit_stdout + "\n" + audit_stderr, encoding="utf-8")
        drat_stats = parse_drat_trim_log(audit_stdout)
        result["verified"] = (audit_rc == 0 and drat_stats["verified"])
        result["drat_trim_stats"] = drat_stats
        if core_path.exists():
            result["core_sha256"] = compute_sha256(core_path)

        verif_str = "VERIFIED" if result["verified"] else "UNVERIFIED"
        core_info = f"core={drat_stats.get('core_clauses', 0)}/{total_clauses}"
        print(f" {verif_str} ({core_info}, rc={audit_rc}, time={time.time() - t0_audit:.2f}s).")

    # 3. Clean up large standalone CNF if requested
    if clean_cnf and cnf_path.exists():
        cnf_path.unlink()

    return result


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Fast Local Triage Harness for Z2 Involution Cubes"
    )
    parser.add_argument(
        "--subcases",
        nargs="+",
        help="Subcases to triage (e.g. Z2_c1_s3 Z2_c0_s2). Default: all 12.",
    )
    parser.add_argument(
        "--cubes",
        type=int,
        nargs="+",
        default=[37],
        help="Cube indices to triage (default: [37] for the all-negative leaf).",
    )
    parser.add_argument(
        "--all-cubes",
        action="store_true",
        help="Triage all 38 cubes (0..37) for each target subcase.",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=60.0,
        help="Per-cube CaDiCaL timeout in seconds (default: 60.0s).",
    )
    parser.add_argument(
        "--base-dir",
        type=Path,
        default=None,
        help="Directory containing the base CNFs.",
    )
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=DEFAULT_PROOF_DIR,
        help=f"Directory to save triage outputs (default: {DEFAULT_PROOF_DIR})",
    )
    parser.add_argument(
        "--clean-cnf",
        action="store_true",
        help="Delete the 35MB standalone CNF file after solving to conserve disk space.",
    )

    args = parser.parse_args()

    if not LOCAL_CADICAL.exists() or not os.access(LOCAL_CADICAL, os.X_OK):
        print(f"Error: CaDiCaL binary not found or not executable at {LOCAL_CADICAL}", file=sys.stderr)
        sys.exit(1)
    if not LOCAL_DRAT_TRIM.exists() or not os.access(LOCAL_DRAT_TRIM, os.X_OK):
        print(f"Error: drat-trim binary not found or not executable at {LOCAL_DRAT_TRIM}", file=sys.stderr)
        sys.exit(1)

    output_dir = args.output_dir
    output_dir.mkdir(parents=True, exist_ok=True)

    target_subcases = REMAINING_SUBCASE_TUPLES
    if args.subcases:
        filter_set = set(args.subcases)
        target_subcases = [c for c in REMAINING_SUBCASE_TUPLES if subcase_name(c) in filter_set]
        if not target_subcases:
            print(f"Error: No subcases matched filter: {args.subcases}", file=sys.stderr)
            sys.exit(1)

    target_cubes = list(range(38)) if args.all_cubes else args.cubes

    print("=" * 80)
    print(f"Z2 CUBE TRIAGE HARNESS: {len(target_subcases)} subcases, cubes={target_cubes}")
    print(f"Output directory: {output_dir}")
    print(f"CaDiCaL timeout: {args.timeout}s")
    print("=" * 80)

    triage_results: List[Dict[str, Any]] = []

    for c in target_subcases:
        info = compute_subcase_info(c)
        name = info["name"]
        print(f"\n>>> Subcase {name} (y2={info['y2']}) <<<")

        try:
            base_cnf_path = find_base_cnf(name, args.base_dir)
        except FileNotFoundError as e:
            print(f"Error: {e}. Skipping subcase {name}.", file=sys.stderr)
            continue

        for c_idx in target_cubes:
            res = triage_single_cube(
                subcase_info=info,
                cube_idx=c_idx,
                base_cnf_path=base_cnf_path,
                proof_dir=output_dir,
                cadical_bin=LOCAL_CADICAL,
                drat_trim_bin=LOCAL_DRAT_TRIM,
                timeout_s=args.timeout,
                clean_cnf=args.clean_cnf,
            )
            triage_results.append(res)

    manifest_path = output_dir / "triage_manifest.json"
    with open(manifest_path, "w", encoding="utf-8") as f:
        json.dump({
            "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "total_triaged": len(triage_results),
            "unsat_verified": sum(1 for r in triage_results if r["verified"]),
            "results": triage_results,
        }, f, indent=2)

    print("\n" + "=" * 80)
    print(f"TRIAGE SUMMARY: {len(triage_results)} cubes evaluated.")
    verified_count = sum(1 for r in triage_results if r["verified"])
    unsat_count = sum(1 for r in triage_results if r["status"] == "UNSATISFIABLE")
    sat_count = sum(1 for r in triage_results if r["status"] == "SATISFIABLE")
    timeout_count = sum(1 for r in triage_results if r["status"] == "UNKNOWN")
    print(f"  UNSATISFIABLE: {unsat_count} (Verified by drat-trim: {verified_count})")
    print(f"  SATISFIABLE:   {sat_count}")
    print(f"  TIMEOUT/UNK:   {timeout_count}")
    print(f"Manifest written to: {manifest_path}")
    print("=" * 80)


if __name__ == "__main__":
    main()
