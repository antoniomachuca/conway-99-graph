#!/usr/bin/env python3
"""Deterministic SAT Cube Exporter for the 12 Surviving hZ2 Subcases.

Decomposes the 12 surviving second-level subcases of hypothesis NoInvolutionOneFixed
(remainingSubcases10 in Conway.Z2TwinBridge) into 38 cubes each, producing 456
total sub-problems.

For each subcase c = (n, y1, s), a 3rd far vertex y2 is selected deterministically as:
    y2 = free_reps([cy0, n, y1, s])[0]
and branches over the 37 remaining partner candidates in free_reps([y2, cy0, n, y1, s]).
The decision tree generates:
  - 37 positive leaves (cubes 0..36): setting candidate k_i true and previous candidates false.
  - 1 all-negative leaf (cube 37): setting all 37 candidates false (immediate counter refutation).

Formula for AND partner variable pv(y, k):
    pv(y, k) = 7057 + 7056 * y + 84 * flip84(y) + k
matching Conway.Z2Cube.pv and Conway.Z2CNF.andvar.

Status: COMPILED / PRODUCTION TOOLING.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import sys
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_OUT_DIR = REPO_ROOT / "instances" / "z2_cubes12"
DEFAULT_BASE_DIRS = [
    REPO_ROOT / "scratch" / "hz2_worktree_archive_20261018" / "feat-hz2-certificates-scratch" / "trackA_20261018" / "z2b_export",
    REPO_ROOT / "instances" / "z2_cubes12" / "base",
]

# Base variable constants from Conway.Z2CNF
BASE_VARS = 599761
MAX_EDGE_VAR = 7056
CY0 = 0  # Fixed root vertex

# 84 pairs of 14 points (a, b) with a < b and a // 2 != b // 2
PAIRS: List[Tuple[int, int]] = [
    (a, b) for a in range(14) for b in range(14) if a < b and a // 2 != b // 2
]
assert len(PAIRS) == 84

IDX: Dict[Tuple[int, int], int] = {p: i for i, p in enumerate(PAIRS)}


def pidx(a: int, b: int) -> int:
    """Index of pair {a, b} in 0..83."""
    return IDX[(min(a, b), max(a, b))]


# flip84 permutation on 84 pairs: swap points across matching edges (a ^ 1, b ^ 1)
FLIP: List[int] = [pidx(a ^ 1, b ^ 1) for a, b in PAIRS]
assert len(FLIP) == 84
assert all(FLIP[FLIP[y]] == y and FLIP[y] != y for y in range(84))


def pv(y: int, k: int) -> int:
    """DIMACS index of AND variable a(y, k, flip84(y)).

    Lean: Cnf.andvar y k (flip84 y)
    = 7057 + y * 7056 + flip84(y) * 84 + k
    """
    assert 0 <= y < 84 and 0 <= k < 84
    val = 7057 + 7056 * y + 84 * FLIP[y] + k
    assert 7057 <= val < BASE_VARS
    return val


def free_reps(used: Sequence[int]) -> List[int]:
    """Orbit representatives k < flip84(k) whose orbit does not intersect used."""
    used_orbs = {u for x in used for u in (x, FLIP[x])}
    return [k for k in range(84) if k < FLIP[k] and k not in used_orbs]


# The 12 surviving second-level subcase tuples (n, y1, s) matching remainingSubcases10
# Case 1: n = 2, y1 = 1, s in {3, 4, 24, 25, 26, 44, 60} (7 subcases)
# Case 0: n = 44, y1 = 1, s in {2, 6, 45, 46, 72}        (5 subcases)
REMAINING_SUBCASE_TUPLES: List[Tuple[int, int, int]] = [
    # Case 1 (cn1 = 2, y1c1 = 1)
    (2, 1, 3),
    (2, 1, 4),
    (2, 1, 24),
    (2, 1, 25),
    (2, 1, 26),
    (2, 1, 44),
    (2, 1, 60),
    # Case 0 (cn0 = 44, y1c0 = 1)
    (44, 1, 2),
    (44, 1, 6),
    (44, 1, 45),
    (44, 1, 46),
    (44, 1, 72),
]


def case_name(n: int) -> str:
    """Return '1' for cn1 (2) or '0' for cn0 (44)."""
    if n == 2:
        return "1"
    if n == 44:
        return "0"
    if n == 1:
        return "2"
    raise ValueError(f"Unknown case identifier n={n}")


def subcase_name(c: Tuple[int, int, int]) -> str:
    """Return canonical name string Z2_c{case}_s{s}."""
    n, _, s = c
    return f"Z2_c{case_name(n)}_s{s}"


def compute_subcase_info(c: Tuple[int, int, int]) -> Dict[str, Any]:
    """Compute all mathematical and tree parameters for subcase tuple c."""
    n, y1, s = c
    name = subcase_name(c)
    U = [CY0, n, y1, s]
    fr_U = free_reps(U)
    assert len(fr_U) == 38, f"Expected 38 free reps for U, got {len(fr_U)}"
    y2 = fr_U[0]
    candidates = free_reps([y2] + U)
    assert len(candidates) == 37, f"Expected 37 candidates for y2, got {len(candidates)}"

    # Generate the 38 cubes (paths of the 1-level decision tree chain)
    cubes: List[List[int]] = []
    # 37 positive leaves:
    for i in range(len(candidates)):
        lits: List[int] = []
        for cand in candidates[:i]:
            lits.append(-pv(y2, cand))
        lits.append(+pv(y2, candidates[i]))
        cubes.append(lits)

    # 38th leaf: all 37 candidates negative
    all_neg = [-pv(y2, cand) for cand in candidates]
    cubes.append(all_neg)

    assert len(cubes) == 38

    return {
        "name": name,
        "tuple": c,
        "n": n,
        "y1": y1,
        "s": s,
        "U": U,
        "y2": y2,
        "candidates": candidates,
        "cubes": cubes,
        "y2_pv_vars": [pv(y2, cand) for cand in candidates],
    }


def compute_sha256(filepath: str | Path) -> str:
    """Compute SHA-256 checksum of a file."""
    h = hashlib.sha256()
    with open(filepath, "rb") as f:
        while chunk := f.read(1024 * 1024):
            h.update(chunk)
    return h.hexdigest()


def find_base_cnf(subcase_name_str: str, base_dir: Path | None = None) -> Path:
    """Locate the base CNF file Z2_c{case}_s{s}.cnf."""
    search_dirs: List[Path] = []
    if base_dir is not None:
        search_dirs.append(base_dir)
    search_dirs.extend(DEFAULT_BASE_DIRS)

    filename = f"{subcase_name_str}.cnf"
    for d in search_dirs:
        p = d / filename
        if p.exists():
            return p

    raise FileNotFoundError(
        f"Could not locate {filename} in any of: {[str(d) for d in search_dirs]}"
    )


def build_standalone_cnf(
    base_cnf_path: Path,
    cube_lits: Sequence[int],
    out_path: Path,
) -> int:
    """Construct a standalone CNF file by appending cube unit clauses to base CNF.

    Updates the header line 'p cnf <nvars> <clauses>' with clause count increased by len(cube_lits).
    Returns total clause count.
    """
    out_path.parent.mkdir(parents=True, exist_ok=True)
    extra_clauses = len(cube_lits)

    with open(base_cnf_path, "r", encoding="ascii") as fin, open(out_path, "w", encoding="ascii") as fout:
        header_found = False
        total_clauses = 0

        for line in fin:
            if not header_found and line.startswith("p cnf "):
                parts = line.split()
                nvars = int(parts[2])
                orig_clauses = int(parts[3])
                total_clauses = orig_clauses + extra_clauses
                fout.write(f"p cnf {nvars} {total_clauses}\n")
                header_found = True
            else:
                fout.write(line)

        assert header_found, f"No 'p cnf' header found in {base_cnf_path}"

        # Append cube unit clauses
        for lit in cube_lits:
            fout.write(f"{lit} 0\n")

    return total_clauses


def export_cubes_file(cubes: Sequence[Sequence[int]], out_path: Path) -> None:
    """Export cubes in Lean cubesText format (space-separated literals per line)."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="ascii") as f:
        for cube in cubes:
            f.write(" ".join(str(lit) for lit in cube) + "\n")


def export_icnf_file(cubes: Sequence[Sequence[int]], out_path: Path) -> None:
    """Export cubes in march_cu .icnf format ('a <lits...> 0' per line)."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="ascii") as f:
        for cube in cubes:
            f.write("a " + " ".join(str(lit) for lit in cube) + " 0\n")


def print_summary() -> None:
    """Print an exhaustive summary of the 12 subcases and their cube structure."""
    print("=" * 90)
    print("Z2 CUBE-AND-CONQUER DOMAIN SPECIFICATION: 12 SUB-CASES (456 CUBES TOTAL)")
    print("=" * 90)
    header = f"{'#':<3} {'Subcase':<12} {'Tuple (n,y1,s)':<16} {'y2':<4} {'# Cand':<8} {'# Cubes':<8} {'Var Range':<24}"
    print(header)
    print("-" * 90)

    total_cubes = 0
    for idx, c in enumerate(REMAINING_SUBCASE_TUPLES, 1):
        info = compute_subcase_info(c)
        var_min = min(info["y2_pv_vars"])
        var_max = max(info["y2_pv_vars"])
        var_range = f"[{var_min}, {var_max}]"
        print(
            f"{idx:<3} {info['name']:<12} {str(info['tuple']):<16} {info['y2']:<4} "
            f"{len(info['candidates']):<8} {len(info['cubes']):<8} {var_range:<24}"
        )
        total_cubes += len(info["cubes"])

    print("-" * 90)
    print(f"Total Subcases: {len(REMAINING_SUBCASE_TUPLES)}")
    print(f"Total Cubes Across All Subcases: {total_cubes} (12 * 38 = 456)")
    print("=" * 90)


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Deterministic SAT Cube Exporter for the 12 Surviving hZ2 Subcases"
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=DEFAULT_OUT_DIR,
        help=f"Output directory for exported files (default: {DEFAULT_OUT_DIR})",
    )
    parser.add_argument(
        "--base-dir",
        type=Path,
        default=None,
        help="Directory containing the 12 base CNFs Z2_c*.cnf",
    )
    parser.add_argument(
        "--format",
        choices=["cubes", "icnf", "standalone", "all"],
        default="cubes",
        help="Export format: 'cubes' (.cubes text), 'icnf' (march_cu format), 'standalone' (.cnf), or 'all'",
    )
    parser.add_argument(
        "--subcases",
        nargs="+",
        help="Filter to export specific subcases (e.g., Z2_c1_s3 Z2_c0_s2)",
    )
    parser.add_argument(
        "--cubes",
        type=int,
        nargs="+",
        help="Filter to export specific cube indices (e.g. --cubes 37 for all-negative leaf)",
    )
    parser.add_argument(
        "--summary",
        action="store_true",
        help="Print subcase specification summary table and exit",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Compute parameters and validate consistency without writing files",
    )

    args = parser.parse_args()

    if args.summary:
        print_summary()
        return

    out_dir = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    cubes_dir = out_dir / "cubes"
    icnf_dir = out_dir / "icnf"
    standalone_dir = out_dir / "standalone"
    base_dir = out_dir / "base"

    manifest_entries: List[Dict[str, Any]] = []

    print(f"Exporting Z2 cubes (format={args.format}, dry_run={args.dry_run})...")

    target_subcases = REMAINING_SUBCASE_TUPLES
    if args.subcases:
        filter_set = set(args.subcases)
        target_subcases = [c for c in REMAINING_SUBCASE_TUPLES if subcase_name(c) in filter_set]
        if not target_subcases:
            print(f"Error: No subcases matched filter: {args.subcases}", file=sys.stderr)
            sys.exit(1)

    for c in target_subcases:
        info = compute_subcase_info(c)
        name = info["name"]
        print(f"-> Processing {name} (y2={info['y2']}, 37 candidates, 38 cubes)...")

        entry: Dict[str, Any] = {
            "name": name,
            "tuple": info["tuple"],
            "y2": info["y2"],
            "candidates": info["candidates"],
            "y2_pv_vars": info["y2_pv_vars"],
            "num_cubes": len(info["cubes"]),
            "files": {},
        }

        # 1. Base CNF handling
        base_cnf_path: Path | None = None
        try:
            base_cnf_path = find_base_cnf(name, args.base_dir)
            entry["base_cnf_found"] = str(base_cnf_path)
            if not args.dry_run and args.format in ("all", "standalone"):
                base_dir.mkdir(parents=True, exist_ok=True)
                dest_base = base_dir / f"{name}.cnf"
                if not dest_base.exists() or dest_base.stat().st_size != base_cnf_path.stat().st_size:
                    shutil.copy2(base_cnf_path, dest_base)
                entry["files"]["base_cnf"] = str(dest_base)
        except FileNotFoundError as e:
            if args.format in ("standalone", "all") and not args.dry_run:
                print(f"Warning: {e}. Skipping standalone CNF generation for {name}.", file=sys.stderr)

        # 2. Format: cubes (.cubes text)
        if args.format in ("cubes", "all") and not args.dry_run:
            cubes_file = cubes_dir / f"{name}.cubes"
            export_cubes_file(info["cubes"], cubes_file)
            entry["files"]["cubes"] = str(cubes_file)
            entry["cubes_sha256"] = compute_sha256(cubes_file)

        # 3. Format: icnf (.icnf march_cu format)
        if args.format in ("icnf", "all") and not args.dry_run:
            icnf_file = icnf_dir / f"{name}.icnf"
            export_icnf_file(info["cubes"], icnf_file)
            entry["files"]["icnf"] = str(icnf_file)
            entry["icnf_sha256"] = compute_sha256(icnf_file)

        # 4. Format: standalone (.cnf)
        if args.format in ("standalone", "all") and base_cnf_path is not None and not args.dry_run:
            cube_indices = range(len(info["cubes"]))
            if args.cubes:
                cube_indices = [idx for idx in cube_indices if idx in args.cubes]

            sub_standalone_dir = standalone_dir / name
            sub_standalone_dir.mkdir(parents=True, exist_ok=True)

            standalone_files = []
            for c_idx in cube_indices:
                cube_lits = info["cubes"][c_idx]
                c_path = sub_standalone_dir / f"{name}_cube_{c_idx:02d}.cnf"
                build_standalone_cnf(base_cnf_path, cube_lits, c_path)
                standalone_files.append({
                    "index": c_idx,
                    "path": str(c_path),
                    "num_literals": len(cube_lits),
                    "is_all_negative": (c_idx == 37),
                    "sha256": compute_sha256(c_path),
                })
            entry["files"]["standalone"] = standalone_files

        manifest_entries.append(entry)

    # Write manifest
    if not args.dry_run:
        manifest_path = out_dir / "cubes_manifest.json"
        with open(manifest_path, "w", encoding="utf-8") as f:
            json.dump({
                "subcases_count": len(manifest_entries),
                "total_cubes": sum(e["num_cubes"] for e in manifest_entries),
                "entries": manifest_entries,
            }, f, indent=2)
        print(f"\nWrote manifest to {manifest_path}")

    print("Deterministic exporter completed successfully.")


if __name__ == "__main__":
    main()
