#!/usr/bin/env python3
"""Level-3 cube exporter for the 12 surviving hZ2 subcases.

Matches `Cube.treeLevel3` in Conway/Z2CubesLevel3.lean, which is `tree2`
from Conway/Z2Cube.lean:

    y2 = free_reps(U)[0]
    y3 = free_reps([y2] + U)[0]
    tree = chain on pv(y2, ·) over free_reps([y2] + U),
           and on each partner r that is not the orbit of y3,
           a second chain on pv(y3, ·) over free_reps([y3, r, y2] + U).

Each subcase has 1298 cubes.  Twelve subcases have 15576 cubes.
The last cube of each tree is the level-2 all-negative leaf.

Unit CNFs written here are the cube literals only.  They are not copies of
the base CNF.  A full cube CNF is the base file plus these units.
`--format standalone` writes that join for one chunk at a time.

Status: COMPILED tooling.  Leaf refutations are PENDING.  This script does
not claim hZ2.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Dict, Iterable, Iterator, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.export_z2_cubes12 import (
    BASE_VARS,
    CY0,
    FLIP,
    REMAINING_SUBCASE_TUPLES,
    build_standalone_cnf,
    compute_sha256,
    find_base_cnf,
    free_reps,
    pv,
    subcase_name,
)

DEFAULT_OUT_DIR = REPO_ROOT / "instances" / "z2_cubes_level3"
CUBES_PER_SUBCASE = 1298
TOTAL_CUBES = 12 * CUBES_PER_SUBCASE

Subcase = Tuple[int, int, int]


def same_orbit(a: int, b: int) -> bool:
    """Lean `sameOrbit a b`: a equals b or a equals flip84 b."""
    return a == b or a == FLIP[b]


def chain_cubes(
    var_of,
    sub_cubes,
    ks: Sequence[int],
) -> List[List[int]]:
    """Cubes of `chain var sub ks`.

    Leaf i sets ks[i] true and ks[:i] false, then appends `sub ks[i]`.
    The last cube sets every ks false.
    """
    if not ks:
        return [[]]
    k = ks[0]
    rest = ks[1:]
    left = [[var_of(k)] + path for path in sub_cubes(k)]
    right = [[-var_of(k)] + path for path in chain_cubes(var_of, sub_cubes, rest)]
    return left + right


def tree2_cubes(used: Sequence[int], y2: int, y3: int) -> List[List[int]]:
    """Cubes of `tree2 used y2 y3`."""
    candidates = free_reps([y2, *used])

    def sub_cubes(r: int) -> List[List[int]]:
        if same_orbit(r, y3):
            return [[]]
        inner = free_reps([y3, r, y2, *used])
        return chain_cubes(lambda m: pv(y3, m), lambda _m: [[]], inner)

    return chain_cubes(lambda k: pv(y2, k), sub_cubes, candidates)


def compute_level3_info(c: Subcase) -> Dict[str, Any]:
    """Tree parameters and cubes for one subcase tuple `(n, y1, s)`."""
    n, y1, s = c
    name = subcase_name(c)
    used = [CY0, n, y1, s]
    reps = free_reps(used)
    if not reps:
        raise RuntimeError(f"{name}: free_reps(U) is empty")
    y2 = reps[0]
    candidates = free_reps([y2, *used])
    if not candidates:
        raise RuntimeError(f"{name}: free_reps(y2 :: U) is empty")
    y3 = candidates[0]
    cubes = tree2_cubes(used, y2, y3)
    if len(cubes) != CUBES_PER_SUBCASE:
        raise RuntimeError(f"{name}: expected {CUBES_PER_SUBCASE} cubes, got {len(cubes)}")
    return {
        "name": name,
        "case_id": name,
        "tuple": c,
        "n": n,
        "y1": y1,
        "s": s,
        "U": used,
        "y2": y2,
        "y3": y3,
        "candidates": candidates,
        "cubes": cubes,
    }


def iter_level3_cubes(
    subcases: Optional[Sequence[Subcase]] = None,
) -> Iterator[Dict[str, Any]]:
    """Yield one cube record at a time, in `remainingSubcases10` order."""
    chosen = list(REMAINING_SUBCASE_TUPLES if subcases is None else subcases)
    global_id = 0
    for c in chosen:
        info = compute_level3_info(c)
        for cube_id, lits in enumerate(info["cubes"]):
            yield {
                "global_id": global_id,
                "case_id": info["case_id"],
                "cube_id": cube_id,
                "tuple": info["tuple"],
                "y2": info["y2"],
                "y3": info["y3"],
                "unit_literals": lits,
                "positive": any(lit > 0 for lit in lits),
            }
            global_id += 1


def select_subcases(names: Optional[Sequence[str]]) -> List[Subcase]:
    if not names:
        return list(REMAINING_SUBCASE_TUPLES)
    wanted = set(names)
    chosen = [c for c in REMAINING_SUBCASE_TUPLES if subcase_name(c) in wanted]
    missing = wanted.difference(subcase_name(c) for c in chosen)
    if missing:
        raise SystemExit(f"Unknown subcases: {sorted(missing)}")
    return chosen


def chunk_records(
    records: Iterable[Dict[str, Any]],
    chunk_size: Optional[int],
    chunk_index: int,
) -> Iterator[Dict[str, Any]]:
    """Keep records whose global position falls in chunk `chunk_index`.

    `global_id` is the index inside the selected subcase list, starting at 0.
    A missing chunk size keeps every record.
    """
    if chunk_size is None:
        if chunk_index != 0:
            raise SystemExit("--chunk-index requires --chunk-size")
        yield from records
        return
    if chunk_size <= 0:
        raise SystemExit("--chunk-size must be positive")
    start = chunk_index * chunk_size
    stop = start + chunk_size
    for rec in records:
        gid = rec["global_id"]
        if gid < start:
            continue
        if gid >= stop:
            break
        yield rec


def units_cnf_text(lits: Sequence[int]) -> str:
    """DIMACS CNF whose clauses are exactly `ConwayCNF.units` of this cube."""
    nvars = max((abs(lit) for lit in lits), default=0)
    if nvars >= BASE_VARS:
        raise RuntimeError(f"cube variable {nvars} is outside the base range")
    lines = [f"p cnf {nvars} {len(lits)}"]
    lines.extend(f"{lit} 0" for lit in lits)
    return "\n".join(lines) + "\n"


def icnf_line(lits: Sequence[int]) -> str:
    """One march_cu cube line."""
    body = " ".join(str(lit) for lit in lits)
    return f"a {body} 0\n"


def cubes_line(lits: Sequence[int]) -> str:
    """One line of `CubeTree.cubesText`."""
    return " ".join(str(lit) for lit in lits) + "\n"


def write_manifest(path: Path, entries: List[Dict[str, Any]], partial: bool) -> None:
    """Write `cubes_level3_manifest.json`.

    The `cubes` object maps `case_id` to `{cube_id: unit_literals}`.
    """
    cubes: Dict[str, Dict[str, List[int]]] = {}
    for entry in entries:
        case_cubes = cubes.setdefault(entry["case_id"], {})
        case_cubes[str(entry["cube_id"])] = entry["unit_literals"]
    payload = {
        "format": "z2-level3-cubes",
        "status": "COMPILED",
        "refutation_status": "PENDING",
        "partial": partial,
        "subcases": len({e["case_id"] for e in entries}),
        "exported_cubes": len(entries),
        "cubes_per_full_subcase": CUBES_PER_SUBCASE,
        "full_campaign_cubes": TOTAL_CUBES,
        "entries": entries,
        "cubes": cubes,
    }
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8") as handle:
        json.dump(payload, handle, indent=2)
        handle.write("\n")


def export_level3(
    out_dir: Path,
    *,
    subcases: Optional[Sequence[Subcase]] = None,
    chunk_size: Optional[int] = None,
    chunk_index: int = 0,
    formats: Sequence[str] = ("cubes", "icnf", "cnf"),
    base_dir: Optional[Path] = None,
    standalone: bool = False,
) -> Dict[str, Any]:
    """Stream the selected cubes to disk.

    Unit `.cnf` and `.icnf` files contain only the cube literals.  Standalone
    CNFs, when requested, are written only for this chunk.
    """
    out_dir.mkdir(parents=True, exist_ok=True)
    records = list(chunk_records(iter_level3_cubes(subcases), chunk_size, chunk_index))
    partial = chunk_size is not None or (
        subcases is not None and len(list(subcases)) != len(REMAINING_SUBCASE_TUPLES)
    )

    by_case: Dict[str, List[Dict[str, Any]]] = {}
    for rec in records:
        by_case.setdefault(rec["case_id"], []).append(rec)

    written: Dict[str, Any] = {"files": [], "cases": sorted(by_case)}
    if "cubes" in formats:
        cubes_dir = out_dir / "cubes"
        cubes_dir.mkdir(parents=True, exist_ok=True)
        for case_id, rows in by_case.items():
            path = cubes_dir / f"{case_id}.cubes"
            with path.open("w", encoding="ascii") as handle:
                for row in rows:
                    handle.write(cubes_line(row["unit_literals"]))
            written["files"].append(str(path))
    if "icnf" in formats:
        icnf_dir = out_dir / "icnf"
        icnf_dir.mkdir(parents=True, exist_ok=True)
        for case_id, rows in by_case.items():
            path = icnf_dir / f"{case_id}.icnf"
            with path.open("w", encoding="ascii") as handle:
                for row in rows:
                    handle.write(icnf_line(row["unit_literals"]))
            written["files"].append(str(path))
    if "cnf" in formats:
        cnf_dir = out_dir / "cnf"
        for row in records:
            case_dir = cnf_dir / row["case_id"]
            case_dir.mkdir(parents=True, exist_ok=True)
            path = case_dir / f"{row['case_id']}_cube_{row['cube_id']:04d}.cnf"
            path.write_text(units_cnf_text(row["unit_literals"]), encoding="ascii")
            written["files"].append(str(path))
    if standalone:
        stand_dir = out_dir / "standalone"
        for row in records:
            base = find_base_cnf(row["case_id"], base_dir)
            dest_dir = stand_dir / row["case_id"]
            dest_dir.mkdir(parents=True, exist_ok=True)
            dest = dest_dir / f"{row['case_id']}_cube_{row['cube_id']:04d}.cnf"
            build_standalone_cnf(base, row["unit_literals"], dest)
            written["files"].append(str(dest))

    manifest_entries = [
        {
            "case_id": row["case_id"],
            "cube_id": row["cube_id"],
            "unit_literals": row["unit_literals"],
        }
        for row in records
    ]
    manifest_path = out_dir / "cubes_level3_manifest.json"
    write_manifest(manifest_path, manifest_entries, partial)
    written["manifest"] = str(manifest_path)
    written["exported_cubes"] = len(records)
    written["manifest_sha256"] = compute_sha256(manifest_path)
    return written


def print_summary() -> None:
    print("Level-3 cubes for the 12 surviving hZ2 subcases")
    print(f"{'subcase':<12} {'y2':>4} {'y3':>4} {'cubes':>8} {'positive':>10}")
    total = 0
    positive = 0
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_level3_info(c)
        n_pos = sum(1 for cube in info["cubes"] if any(lit > 0 for lit in cube))
        print(f"{info['name']:<12} {info['y2']:>4} {info['y3']:>4} {len(info['cubes']):>8} {n_pos:>10}")
        total += len(info["cubes"])
        positive += n_pos
    print(f"total cubes {total}")
    print(f"positive leaves {positive}")
    print(f"all-negative leaves {total - positive}")
    print("refutation status: PENDING, except the 12 final all-negative leaves")
    print("which repeat the certified level-2 leaf 37")


def main(argv: Optional[Sequence[str]] = None) -> None:
    parser = argparse.ArgumentParser(description="Export level-3 hZ2 cubes")
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--base-dir", type=Path, default=None)
    parser.add_argument(
        "--format",
        choices=["cubes", "icnf", "cnf", "units", "standalone", "all"],
        default="units",
        help="units writes .cubes, .icnf, and unit .cnf files. "
        "standalone also joins each cube onto the base CNF.",
    )
    parser.add_argument("--subcases", nargs="+")
    parser.add_argument("--chunk-size", type=int, default=None)
    parser.add_argument("--chunk-index", type=int, default=0)
    parser.add_argument("--summary", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args(argv)

    if args.summary or args.dry_run:
        print_summary()
        return

    if args.format == "standalone" and args.chunk_size is None:
        raise SystemExit(
            "Refusing to write 15576 full CNFs. Pass --chunk-size, for example 50."
        )

    formats: List[str]
    standalone = False
    if args.format == "units":
        formats = ["cubes", "icnf", "cnf"]
    elif args.format == "all":
        formats = ["cubes", "icnf", "cnf"]
        standalone = True
        if args.chunk_size is None:
            raise SystemExit("Refusing to write 15576 full CNFs. Pass --chunk-size.")
    elif args.format == "standalone":
        formats = []
        standalone = True
    else:
        formats = [args.format]

    chosen = select_subcases(args.subcases)
    result = export_level3(
        args.out_dir,
        subcases=chosen,
        chunk_size=args.chunk_size,
        chunk_index=args.chunk_index,
        formats=formats,
        base_dir=args.base_dir,
        standalone=standalone,
    )
    print(
        f"exported {result['exported_cubes']} cubes to {result['manifest']} "
        f"sha256 {result['manifest_sha256']}"
    )


if __name__ == "__main__":
    main()
