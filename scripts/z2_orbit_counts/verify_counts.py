"""Automated Cross-Verification Harness for Substructure and Involution Counts.

Compares cell-by-cell numerical equality between Method 1 (combinatorial search)
and Method 2 (algebraic / matrix / closed-form) CSV outputs.
Also independently validates Paley(9) rows against the exact theoretical ground truth
established by hand derivation.

Returns exit code 0 if all cells agree; non-zero on any discrepancy.
"""

import argparse
import csv
import os
import sys
from typing import Dict, List, Tuple


PALEY9_THEORETICAL_GLOBAL = {
    "graph": "Paley9",
    "n": 9,
    "k": 4,
    "triangles_K3": 6,
    "induced_C4": 9,
    "induced_C5": 0,
    "induced_C6_H": 6,
    "grids_K3xK3": 1,
    "n3_disjoint_2edges": 0,
    "prism_K2xK3_3edges": 6,
    "induced_K13": 0,
    "induced_P4": 36,
    "Reimbayev_H0": 6,
    "H_minus_H0": 0,
}

PALEY9_THEORETICAL_INV = {
    "graph": "Paley9",
    "iso_class": "Paley9_class0",
    "m": 2,
    "K_size": 1,
    "K_type": "K2",
    "P_t": 2,
    "E": 0,
    "fixed_K3": 2,
    "fixed_C4": 1,
    "fixed_C5": 0,
    "fixed_C6": 2,
    "fixed_grids_through_a": 1,
    "fixed_K13": 0,
    "fixed_P4": 4,
    "fixed_K2xK3": 2,
}


def parse_cell(val: str):
    """Parse string value into integer or stripped string."""
    val = val.strip()
    try:
        return int(val)
    except ValueError:
        try:
            return float(val)
        except ValueError:
            return val


def read_csv_rows(path: str) -> List[Dict[str, str]]:
    """Read CSV file into list of row dictionaries."""
    if not os.path.isfile(path):
        raise FileNotFoundError(f"CSV file not found: {path}")
    with open(path, "r", encoding="utf-8") as f:
        reader = csv.DictReader(f)
        return list(reader)


def compare_csv_files(
    path1: str, path2: str, label: str
) -> Tuple[bool, int, List[str]]:
    """Compare two CSV files cell-by-cell.

    Returns (is_equal, total_cells_checked, diff_messages).
    """
    rows1 = read_csv_rows(path1)
    rows2 = read_csv_rows(path2)

    diffs: List[str] = []
    cells_checked = 0

    if len(rows1) != len(rows2):
        diffs.append(
            f"[{label}] Row count mismatch: {len(rows1)} rows in {path1} vs {len(rows2)} rows in {path2}"
        )
        return False, cells_checked, diffs

    if not rows1:
        return True, 0, diffs

    fields1 = list(rows1[0].keys())
    fields2 = list(rows2[0].keys())

    if fields1 != fields2:
        diffs.append(
            f"[{label}] Header mismatch:\n  M1: {fields1}\n  M2: {fields2}"
        )
        return False, cells_checked, diffs

    for row_idx, (r1, r2) in enumerate(zip(rows1, rows2)):
        for f in fields1:
            cells_checked += 1
            v1_raw = r1.get(f, "")
            v2_raw = r2.get(f, "")
            v1 = parse_cell(v1_raw)
            v2 = parse_cell(v2_raw)
            if v1 != v2:
                graph_id = r1.get("graph", f"row_{row_idx}")
                diffs.append(
                    f"[{label}] Discrepancy at row {row_idx} ({graph_id}), field '{f}': "
                    f"Method 1 = {v1_raw!r} ({type(v1).__name__}) vs Method 2 = {v2_raw!r} ({type(v2).__name__})"
                )

    return (len(diffs) == 0), cells_checked, diffs


def verify_paley9_ground_truth(rows: List[Dict[str, str]], label: str) -> Tuple[bool, List[str]]:
    """Verify that Paley(9) rows in rows match exact theoretical values."""
    diffs = []
    paley_rows = [r for r in rows if r.get("graph") == "Paley9"]
    if not paley_rows:
        return True, diffs

    for r in paley_rows:
        # Check global fields if present
        for k, expected in PALEY9_THEORETICAL_GLOBAL.items():
            if k in r:
                actual = parse_cell(r[k])
                if actual != expected:
                    diffs.append(
                        f"[{label} Ground Truth] Paley(9) global field '{k}': expected {expected}, got {actual}"
                    )
        # Check involution fields if present
        for k, expected in PALEY9_THEORETICAL_INV.items():
            if k in r:
                actual = parse_cell(r[k])
                if actual != expected:
                    diffs.append(
                        f"[{label} Ground Truth] Paley(9) involution field '{k}': expected {expected}, got {actual}"
                    )

    return (len(diffs) == 0), diffs


def main():
    parser = argparse.ArgumentParser(
        description="Verify cell-by-cell numerical equality between Method 1 and Method 2 CSVs."
    )
    parser.add_argument(
        "--global_m1",
        type=str,
        required=True,
        help="Path to Method 1 global counts CSV.",
    )
    parser.add_argument(
        "--global_m2",
        type=str,
        required=True,
        help="Path to Method 2 global counts CSV.",
    )
    parser.add_argument(
        "--inv_m1",
        type=str,
        default=None,
        help="Path to Method 1 per-involution counts CSV (optional).",
    )
    parser.add_argument(
        "--inv_m2",
        type=str,
        default=None,
        help="Path to Method 2 per-involution counts CSV (optional).",
    )

    args = parser.parse_args()

    all_passed = True
    total_cells = 0
    all_diffs: List[str] = []

    print("=== Substructure & Involution Counts Cross-Verification ===")

    # 1. Compare Global CSVs
    print(f"\n[1] Verifying Global Counts: {args.global_m1} vs {args.global_m2}")
    g_ok, g_cells, g_diffs = compare_csv_files(
        args.global_m1, args.global_m2, "Global Counts"
    )
    total_cells += g_cells
    if not g_ok:
        all_passed = False
        all_diffs.extend(g_diffs)
        print(f"  FAILED: {len(g_diffs)} discrepancies found.")
        for d in g_diffs:
            print(f"    - {d}")
    else:
        print(f"  PASSED: The two methods agree on all {g_cells} cells.")

    # Validate Paley(9) ground truth in global CSVs
    g_rows = read_csv_rows(args.global_m1)
    gt_ok, gt_diffs = verify_paley9_ground_truth(g_rows, "Global")
    if not gt_ok:
        all_passed = False
        all_diffs.extend(gt_diffs)
        print("  FAILED: Paley(9) global ground-truth violation:")
        for d in gt_diffs:
            print(f"    - {d}")
    else:
        print("  PASSED: Paley(9) global theoretical ground truth verified.")

    # 2. Compare Involution CSVs if provided
    if args.inv_m1 and args.inv_m2:
        print(f"\n[2] Verifying Involution Counts: {args.inv_m1} vs {args.inv_m2}")
        i_ok, i_cells, i_diffs = compare_csv_files(
            args.inv_m1, args.inv_m2, "Involution Counts"
        )
        total_cells += i_cells
        if not i_ok:
            all_passed = False
            all_diffs.extend(i_diffs)
            print(f"  FAILED: {len(i_diffs)} discrepancies found.")
            for d in i_diffs:
                print(f"    - {d}")
        else:
            print(f"  PASSED: The two methods agree on all {i_cells} cells.")

        # Validate Paley(9) involution ground truth
        i_rows = read_csv_rows(args.inv_m1)
        gt_inv_ok, gt_inv_diffs = verify_paley9_ground_truth(i_rows, "Involution")
        if not gt_inv_ok:
            all_passed = False
            all_diffs.extend(gt_inv_diffs)
            print("  FAILED: Paley(9) involution ground-truth violation:")
            for d in gt_inv_diffs:
                print(f"    - {d}")
        else:
            print("  PASSED: Paley(9) involution theoretical ground truth verified.")

    print("\n============================================================")
    if all_passed:
        print(f"VERIFICATION STATUS: PASSED: The two methods agree on all {total_cells} cells.")
        sys.exit(0)
    else:
        print(f"VERIFICATION STATUS: FAILED ({len(all_diffs)} total discrepancies).")
        sys.exit(1)


if __name__ == "__main__":
    main()
