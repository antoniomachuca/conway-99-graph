#!/usr/bin/env python3
"""Maps drat-trim core clauses back to CNF segments and variables.

Spec: h1_prep (H1, coder)
"""
import argparse
import collections
import json
import os
import re
import sys
from typing import Any, Dict, List, Set, Tuple


def parse_dimacs_clauses(path: str) -> List[List[int]]:
    clauses: List[List[int]] = []
    with open(path, "r") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("c") or line.startswith("p "):
                continue
            toks = line.split()
            lits = []
            for tok in toks:
                if tok == "0":
                    clauses.append(lits)
                    lits = []
                else:
                    lits.append(int(tok))
            if lits:
                clauses.append(lits)
    return clauses


def map_core(cnf_path: str, map_path: str, core_path: str) -> Dict[str, Any]:
    with open(map_path, "r") as f:
        map_data = json.load(f)

    n = map_data["n"]
    W = map_data["W"]
    num_W = len(W)
    num_page_vars = n * num_W
    segments = map_data["segments"]

    # Build clause index -> segment label
    # segments are [first_clause, last_clause, label] (1-based)
    # Total clauses
    nclauses = map_data["nclauses"]
    clause_segment: List[str] = [""] * (nclauses + 1)
    for first_c, last_c, label in segments:
        for c in range(first_c, last_c + 1):
            if c <= nclauses:
                clause_segment[c] = label

    # Read CNF clauses
    cnf_clauses = parse_dimacs_clauses(cnf_path)
    cnf_clause_map: Dict[Tuple[int, ...], List[Tuple[int, str]]] = collections.defaultdict(list)
    for idx, cl in enumerate(cnf_clauses, 1):
        key = tuple(sorted(cl))
        label = clause_segment[idx] if idx <= nclauses else ""
        cnf_clause_map[key].append((idx, label))

    # Read core clauses
    core_clauses = parse_dimacs_clauses(core_path)

    matched_count = 0
    unmatched_clauses: List[List[int]] = []
    family_counts: Dict[str, int] = collections.defaultdict(int)
    segment_counts: Dict[str, int] = collections.defaultdict(int)
    points: Set[int] = set()
    page_vars: Set[Tuple[int, int]] = set()

    for cl in core_clauses:
        key = tuple(sorted(cl))
        if key in cnf_clause_map:
            matched_count += 1
            # Take the segment label from the matched clause
            matches = cnf_clause_map[key]
            label = matches[0][1]
            family = label.split()[0] if label else "UNKNOWN"
            family_counts[family] += 1
            segment_counts[label] += 1

            # Extract points that occur in the label
            pts = re.findall(r"[xyz]=(\d+)", label)
            for p in pts:
                points.add(int(p))

            # Extract page variables that occur in core clause
            for lit in cl:
                v = abs(lit)
                if 1 <= v <= num_page_vars:
                    v0 = v - 1
                    x = v0 // num_W
                    w = v0 % num_W
                    page_vars.add((x, w))
        else:
            unmatched_clauses.append(cl)

    res: Dict[str, Any] = {
        "num_core_clauses": len(core_clauses),
        "num_matched_core_clauses": matched_count,
        "num_unmatched_core_clauses": len(unmatched_clauses),
        "unmatched_clauses": unmatched_clauses,
        "family_counts": dict(family_counts),
        "segment_counts": dict(segment_counts),
        "points": sorted(list(points)),
        "page_variables": sorted([list(p) for p in page_vars]),
    }
    return res


def main() -> None:
    parser = argparse.ArgumentParser(description="Map DRAT-trim core clauses to CNF segments")
    parser.add_argument("--cnf", type=str, required=True, help="Path to CNF file")
    parser.add_argument("--map", type=str, required=True, help="Path to map JSON file")
    parser.add_argument("--core", type=str, required=True, help="Path to core CNF file")
    parser.add_argument("--out", type=str, default=None, help="Path to output JSON")

    args = parser.parse_args()

    res = map_core(args.cnf, args.map, args.core)

    if args.out:
        os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
        with open(args.out, "w") as f:
            json.dump(res, f, indent=2)

    print(f"Core clauses: {res['num_core_clauses']}")
    print(f"Matched clauses: {res['num_matched_core_clauses']}")
    print(f"Unmatched clauses: {res['num_unmatched_core_clauses']}")
    print(f"Family counts: {res['family_counts']}")
    print(f"Points involved in core labels: {res['points']}")
    print(f"Number of distinct page variables in core: {len(res['page_variables'])}")
    if res["unmatched_clauses"]:
        print(f"ERROR: {len(res['unmatched_clauses'])} unmatched core clauses!")
        sys.exit(1)


if __name__ == "__main__":
    main()
