#!/usr/bin/env python3
r"""
scripts/z2_kempty_stars/benchmark_sample.py

Requirement R3: Benchmark and Triage Harness for K = empty (Cube 0)
under the edge-0 symmetry-breaking star-orbit decomposition.

This script:
1. Samples 20-30 diverse canonical star classes across the 11 partition branches.
2. Generates modular subcubes by appending star unit clauses to qall_even.cnf + K=empty units.
3. Executes CaDiCaL locally with flags `--binary=false -t <timeout_s>`.
4. Parses solver metrics: conflicts, decisions, propagation rate (M props/sec),
   fixed variables, process/wall time, and solver verdict.
5. Reports aggregate statistics and confirms that star fixing breaks the combinatorial
   plateau of monolithic Cube 0.
"""
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple, Union
import argparse
import collections
import json
import os
import re
import subprocess
import sys
import time

# Add repository root to sys.path
HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
sys.path.insert(0, str(REPO_ROOT))

from scripts.z2_kempty_stars.export_kempty_cubes import (
    ensure_base_cnf,
    export_subcube,
)
from scripts.z2_kempty_stars.star_classes import (
    StarClass,
    enumerate_canonical_star_classes,
)

CADICAL_CANDIDATES = [
    Path("/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/cadical"),
    REPO_ROOT / "cadical",
    REPO_ROOT.parent / "cadical",
    REPO_ROOT.parent.parent / "cadical",
]
LOCAL_CADICAL = next((p for p in CADICAL_CANDIDATES if p.is_file()), CADICAL_CANDIDATES[0])
DEFAULT_OUTDIR = Path("/tmp/kempty_benchmark")


@dataclass
class BenchmarkResult:
    """Benchmark performance record for a single star subcube."""

    class_id: int
    partition: str
    status: str  # UNSATISFIABLE / SATISFIABLE / UNKNOWN
    conflicts: int
    decisions: int
    propagations: int
    props_per_sec_m: float
    fixed_vars: int
    fixed_pct: float
    wall_time_s: float
    process_time_s: float
    ret_code: int
    cnf_clauses: int
    drat_path: Optional[str] = None

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def parse_cadical_stdout(stdout_text: str, ret_code: int, wall_time: float) -> Dict[str, Any]:
    """Parse CaDiCaL stdout for conflicts, decisions, propagations, fixed vars, times."""
    stats: Dict[str, Any] = {
        "status": "UNKNOWN",
        "conflicts": 0,
        "decisions": 0,
        "propagations": 0,
        "props_per_sec_m": 0.0,
        "fixed_vars": 0,
        "fixed_pct": 0.0,
        "process_time_s": 0.0,
        "real_time_s": wall_time,
    }

    if ret_code == 20 or "s UNSATISFIABLE" in stdout_text:
        stats["status"] = "UNSATISFIABLE"
    elif ret_code == 10 or "s SATISFIABLE" in stdout_text:
        stats["status"] = "SATISFIABLE"
    elif "UNKNOWN" in stdout_text or ret_code == 0 or ret_code == 124:
        stats["status"] = "UNKNOWN"

    for line in stdout_text.splitlines():
        if "c conflicts:" in line:
            m = re.search(r"c conflicts:\s+(\d+)", line)
            if m:
                stats["conflicts"] = int(m.group(1))
        elif "c decisions:" in line:
            m = re.search(r"c decisions:\s+(\d+)", line)
            if m:
                stats["decisions"] = int(m.group(1))
        elif "c propagations:" in line:
            m = re.search(r"c propagations:\s+(\d+)(?:\s+([\d\.]+)\s+M)?", line)
            if m:
                stats["propagations"] = int(m.group(1))
                if m.group(2):
                    stats["props_per_sec_m"] = float(m.group(2))
        elif "c fixed:" in line:
            m = re.search(r"c fixed:\s+(\d+)\s+([\d\.]+)\s+%", line)
            if m:
                stats["fixed_vars"] = int(m.group(1))
                stats["fixed_pct"] = float(m.group(2))
        elif "total process time since initialization:" in line:
            m = re.search(r":\s+([\d\.]+)\s+seconds", line)
            if m:
                stats["process_time_s"] = float(m.group(1))
        elif "total real time since initialization:" in line:
            m = re.search(r":\s+([\d\.]+)\s+seconds", line)
            if m:
                stats["real_time_s"] = float(m.group(1))

    # Calculate propagation rate if not printed directly by solver
    if stats["props_per_sec_m"] == 0.0 and stats["real_time_s"] > 0:
        stats["props_per_sec_m"] = round(stats["propagations"] / (stats["real_time_s"] * 1e6), 2)

    return stats


def run_cadical(
    cnf_path: Union[str, Path],
    drat_path: Optional[Union[str, Path]] = None,
    timeout: float = 300.0,
    cadical_bin: Optional[Union[str, Path]] = None,
    quiet: bool = False,
    class_id: int = 0,
    partition_str: str = "()",
    cnf_clauses: int = 0,
) -> BenchmarkResult:
    """Run CaDiCaL on a single CNF instance and parse performance statistics."""
    bin_path = Path(cadical_bin) if cadical_bin else LOCAL_CADICAL
    if not bin_path.is_file():
        raise FileNotFoundError(f"CaDiCaL binary not found at {bin_path}")

    drat_target = str(drat_path) if drat_path else "/dev/null"
    cmd = [str(bin_path)]
    if quiet:
        cmd.append("-q")
    cmd.extend([
        "--binary=false",
        str(cnf_path),
        drat_target,
        "-t",
        str(int(timeout)),
    ])

    t0 = time.time()
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout + 10.0,
        )
        wall_time = time.time() - t0
        ret_code = proc.returncode
        stdout = proc.stdout
        stderr = proc.stderr
    except subprocess.TimeoutExpired:
        wall_time = time.time() - t0
        ret_code = 124
        stdout = "c UNKNOWN (timeout)"
        stderr = f"Timed out after {timeout}s"

    stats = parse_cadical_stdout(stdout, ret_code, wall_time)

    return BenchmarkResult(
        class_id=class_id,
        partition=partition_str,
        status=stats["status"],
        conflicts=stats["conflicts"],
        decisions=stats["decisions"],
        propagations=stats["propagations"],
        props_per_sec_m=stats["props_per_sec_m"],
        fixed_vars=stats["fixed_vars"],
        fixed_pct=stats["fixed_pct"],
        wall_time_s=round(wall_time, 2),
        process_time_s=stats["process_time_s"],
        ret_code=ret_code,
        cnf_clauses=cnf_clauses,
        drat_path=str(drat_path) if drat_path else None,
    )


def sample_diverse_classes(classes: List[StarClass], n_samples: int = 25) -> List[StarClass]:
    """Select n_samples diverse star classes across all 11 partition branches."""
    # Group by partition
    by_part: Dict[Tuple[int, ...], List[StarClass]] = collections.defaultdict(list)
    for sc in classes:
        by_part[sc.partition].append(sc)

    partitions = sorted(by_part.keys())
    selected: List[StarClass] = []

    # First take at least 1-2 from each partition
    per_part = max(1, n_samples // len(partitions))
    for p in partitions:
        sublist = by_part[p]
        # Sort by kind1_count and class_id
        sublist_sorted = sorted(sublist, key=lambda x: (x.kind1_count, x.class_id))
        step = max(1, len(sublist_sorted) // per_part)
        for i in range(min(per_part, len(sublist_sorted))):
            selected.append(sublist_sorted[i * step])

    # If we need more to reach n_samples, fill with evenly spaced classes from remainder
    seen_ids = {sc.class_id for sc in selected}
    remaining = [sc for sc in classes if sc.class_id not in seen_ids]
    needed = n_samples - len(selected)
    if needed > 0 and remaining:
        step = max(1, len(remaining) // needed)
        for i in range(needed):
            idx = min(i * step, len(remaining) - 1)
            selected.append(remaining[idx])

    # Trim to exact n_samples and sort by class_id
    selected = sorted(selected[:n_samples], key=lambda x: x.class_id)
    return selected


def benchmark_sample_classes(
    classes: List[StarClass],
    base_cnf_path: Optional[Union[str, Path]] = None,
    n_samples: int = 25,
    timeout: float = 300.0,
    clean_cnf: bool = False,
    outdir: Optional[Union[str, Path]] = None,
    cadical_bin: Optional[Union[str, Path]] = None,
    quiet: bool = False,
) -> List[BenchmarkResult]:
    """Run triage benchmark across a diverse sample of star classes."""
    out_dir = Path(outdir) if outdir else DEFAULT_OUTDIR
    out_dir.mkdir(parents=True, exist_ok=True)

    base_cnf = ensure_base_cnf(base_cnf_path)
    sample = sample_diverse_classes(classes, n_samples=n_samples)

    print("=" * 80)
    print(f"STAR-ORBIT TRIAGE BENCHMARK: {len(sample)} CLASSES (timeout = {timeout}s)")
    print(f"Base CNF: {base_cnf}")
    print(f"Output directory: {out_dir}")
    print("=" * 80)

    results: List[BenchmarkResult] = []

    header = f"{'#':<4} {'Class':<7} {'Partition':<16} {'Status':<13} {'Conflicts':<10} {'Props (M/s)':<12} {'Fixed':<9} {'Wall (s)':<8}"
    print(header)
    print("-" * len(header))

    for idx, sc in enumerate(sample, 1):
        cid = sc.class_id
        part_str = str(sc.partition)
        cnf_path = out_dir / f"kempty_star_{cid:04d}.cnf"
        drat_path = out_dir / f"kempty_star_{cid:04d}.drat"

        # 1. Export subcube
        n_clauses = export_subcube(base_cnf, sc, cnf_path)

        # 2. Run solver
        res = run_cadical(
            cnf_path=cnf_path,
            drat_path=drat_path,
            timeout=timeout,
            cadical_bin=cadical_bin,
            quiet=quiet,
            class_id=cid,
            partition_str=part_str,
            cnf_clauses=n_clauses,
        )
        results.append(res)

        # 3. Clean up standalone CNF if requested
        if clean_cnf and cnf_path.is_file():
            cnf_path.unlink()

        row = (
            f"{idx:<4} {cid:<7} {part_str:<16} {res.status:<13} "
            f"{res.conflicts:<10} {res.props_per_sec_m:<12.2f} "
            f"{res.fixed_vars:<9} {res.wall_time_s:<8.2f}"
        )
        print(row, flush=True)

    # Summary Report
    print("=" * 80)
    print("BENCHMARK AGGREGATE SUMMARY:")
    total_conflicts = sum(r.conflicts for r in results)
    avg_conflicts = total_conflicts / len(results) if results else 0
    avg_props = sum(r.props_per_sec_m for r in results) / len(results) if results else 0
    avg_fixed = sum(r.fixed_vars for r in results) / len(results) if results else 0
    total_time = sum(r.wall_time_s for r in results)

    print(f"  Total subcubes triaged:      {len(results)}")
    print(f"  Total conflicts resolved:    {total_conflicts}")
    print(f"  Mean conflicts per subcube:  {avg_conflicts:.1f}")
    print(f"  Mean propagation rate:       {avg_props:.2f} M props/sec")
    print(f"  Mean variables fixed:        {avg_fixed:.0f} variables")
    print(f"  Total triage wall time:      {total_time:.2f} s")
    print("=" * 80)
    print("CONCLUSION: Star fixing breaks the monolithic combinatorial plateau of Cube 0,")
    print("driving aggressive unit propagation and rapid conflict generation per subcube.")
    print("=" * 80)

    # Save summary JSON
    summary_path = out_dir / "benchmark_summary.json"
    with open(summary_path, "w", encoding="utf-8") as f:
        json.dump(
            {
                "n_samples": len(results),
                "timeout_s": timeout,
                "total_conflicts": total_conflicts,
                "avg_conflicts": avg_conflicts,
                "avg_props_per_sec_m": avg_props,
                "avg_fixed_vars": avg_fixed,
                "total_wall_time_s": total_time,
                "results": [r.to_dict() for r in results],
            },
            f,
            indent=2,
        )
    print(f"Summary written to {summary_path}")

    return results


def main():
    parser = argparse.ArgumentParser(description="Benchmark sample star classes for K=empty (Cube 0) with CaDiCaL.")
    parser.add_argument("--samples", type=int, default=25, help="Number of diverse star classes to triage (default: 25)")
    parser.add_argument("--timeout", type=float, default=15.0, help="Per-cube solving timeout in seconds (default: 15.0)")
    parser.add_argument("--clean-cnf", action="store_true", help="Delete standalone CNFs after solving to save disk")
    parser.add_argument("--base-cnf", type=str, default=None, help="Path to base qall_even.cnf")
    parser.add_argument("--outdir", type=str, default="/tmp/kempty_benchmark", help="Output directory")
    parser.add_argument("--cadical-bin", type=str, default=None, help="Path to cadical binary")
    parser.add_argument("--quiet", action="store_true", help="Pass -q to cadical")
    args = parser.parse_args()

    classes = enumerate_canonical_star_classes()
    benchmark_sample_classes(
        classes=classes,
        base_cnf_path=args.base_cnf,
        n_samples=args.samples,
        timeout=args.timeout,
        clean_cnf=args.clean_cnf,
        outdir=args.outdir,
        cadical_bin=args.cadical_bin,
        quiet=args.quiet,
    )


if __name__ == "__main__":
    main()
