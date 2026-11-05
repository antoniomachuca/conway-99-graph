#!/usr/bin/env python3
"""Independent page checker for Conway 99-graph C3b line configurations.

Spec: h3_audit (H3, auditor)
Independence rule: Written strictly from spec definitions without consulting
c3b_cnf.py or phi_search.py.
"""
import argparse
import json
import os
import sys
from typing import Any, Dict, List, Set, Tuple


def get_W(n: int) -> List[Tuple[int, int]]:
    """Return canonical W: [(i, j) for i in range(n) for j in range(i+1, n) if j != i ^ 1]."""
    return [(i, j) for i in range(n) for j in range(i + 1, n) if j != i ^ 1]


def get_tau(W: List[Tuple[int, int]]) -> List[int]:
    """Return index map for involution tau: tau(i, j) = sorted(i^1, j^1)."""
    W_map = {pair: idx for idx, pair in enumerate(W)}
    tau = []
    for i, j in W:
        t_pair = tuple(sorted((i ^ 1, j ^ 1)))
        tau.append(W_map[t_pair])
    return tau


def compute_R(n: int, mu: List[int], nu: List[int]) -> List[List[int]]:
    """R(z, x) = 2 - [x = z] - [x = z'] - [x = mu[z]] - [x = nu[z']]."""
    R = [[2 for _ in range(n)] for _ in range(n)]
    for z in range(n):
        z_twin = z ^ 1
        mu_z = mu[z]
        nu_ztwin = nu[z_twin]
        for x in range(n):
            val = 2
            if x == z:
                val -= 1
            if x == z_twin:
                val -= 1
            if x == mu_z:
                val -= 1
            if x == nu_ztwin:
                val -= 1
            R[z][x] = val
    return R


def compute_N(n: int, mu: List[int], nu: List[int]) -> List[List[int]]:
    """N(x, z) = 2 - [z = nu[x]] - [z = x'] - [z = nu[mu[x]]] - [z = mu[nu[x]]]."""
    N = [[2 for _ in range(n)] for _ in range(n)]
    for x in range(n):
        nu_x = nu[x]
        x_twin = x ^ 1
        nu_mu_x = nu[mu[x]]
        mu_nu_x = mu[nu[x]]
        for z in range(n):
            val = 2
            if z == nu_x:
                val -= 1
            if z == x_twin:
                val -= 1
            if z == nu_mu_x:
                val -= 1
            if z == mu_nu_x:
                val -= 1
            N[x][z] = val
    return N


def check(m: int, mu: List[int], nu: List[int], pages: List[Any]) -> Tuple[bool, List[Dict[str, Any]]]:
    """Check whether a page assignment is valid according to D1, D2, D3, D4, B.

    Parameters:
      m: 7 or 11
      mu: fixed-point-free involution on 2m - 2 points
      nu: fixed-point-free involution on 2m - 2 points
      pages: list of n collections of w indices in W

    Returns:
      (ok: bool, violations: list of dicts with family and details)
    """
    n = 2 * m - 2
    if len(mu) != n or len(nu) != n:
        return False, [{"family": "INIT", "error": f"Invalid mu or nu length: expected {n}"}]
    if len(pages) != n:
        return False, [{"family": "INIT", "error": f"Invalid pages length: expected {n}, got {len(pages)}"}]

    W = get_W(n)
    num_W = len(W)
    tau = get_tau(W)

    H_sets = [set(p) for p in pages]

    # Precalculate Phi(w) = {x : w in H_x}
    Phi: List[List[int]] = [[] for _ in range(num_W)]
    for x, H_x in enumerate(H_sets):
        for w in H_x:
            if 0 <= w < num_W:
                Phi[w].append(x)
            else:
                return False, [{"family": "INIT", "error": f"w index out of bounds: {w} not in [0, {num_W})"}]

    violations: List[Dict[str, Any]] = []

    # D1: every w lies in exactly two pages
    for w in range(num_W):
        deg = len(Phi[w])
        if deg != 2:
            violations.append({
                "family": "D1",
                "w": w,
                "pair": W[w],
                "actual": deg,
                "expected": 2,
                "pages": list(Phi[w]),
            })

    # D2: |H_x ∩ H_y| = 1 - [y = mu[x]] for all x != y
    for x in range(n):
        for y in range(x + 1, n):
            actual = len(H_sets[x] & H_sets[y])
            expected = 0 if y == mu[x] else 1
            if actual != expected:
                violations.append({
                    "family": "D2",
                    "x": x,
                    "y": y,
                    "actual": actual,
                    "expected": expected,
                })

    # D3: number of w in H_x that contain z equals R(z, x) for all x, z
    R = compute_R(n, mu, nu)
    for z in range(n):
        for x in range(n):
            actual = sum(1 for w in H_sets[x] if z in W[w])
            expected = R[z][x]
            if actual != expected:
                violations.append({
                    "family": "D3",
                    "z": z,
                    "x": x,
                    "actual": actual,
                    "expected": expected,
                })

    # D4: |{w in H_x : tau(w) in H_z}| = N(x, z) for all x, z (including x == z)
    N = compute_N(n, mu, nu)
    for x in range(n):
        for z in range(n):
            actual = sum(1 for w in H_sets[x] if tau[w] in H_sets[z])
            expected = N[x][z]
            if actual != expected:
                violations.append({
                    "family": "D4",
                    "x": x,
                    "z": z,
                    "actual": actual,
                    "expected": expected,
                })

    # B: w -> Phi(w) is a bijection from W onto S
    # S = unordered pairs {x, y}, x != y, y != mu[x]
    S: Set[Tuple[int, int]] = set()
    for x in range(n):
        for y in range(x + 1, n):
            if y != mu[x]:
                S.add((x, y))

    image_pairs: List[Tuple[int, int]] = []
    b_corrupt = False
    for w in range(num_W):
        pw = Phi[w]
        if len(pw) != 2:
            violations.append({
                "family": "B",
                "subtype": "not_pair",
                "w": w,
                "phi": pw,
            })
            b_corrupt = True
        else:
            p1, p2 = sorted(pw)
            if p2 == mu[p1]:
                violations.append({
                    "family": "B",
                    "subtype": "mu_pair",
                    "w": w,
                    "pair": (p1, p2),
                })
                b_corrupt = True
            else:
                image_pairs.append((p1, p2))

    if not b_corrupt:
        seen = set()
        duplicates = set()
        for pair in image_pairs:
            if pair in seen:
                duplicates.add(pair)
            seen.add(pair)
        if duplicates:
            violations.append({
                "family": "B",
                "subtype": "duplicates",
                "duplicates": list(duplicates),
            })
        missing = S - seen
        if missing:
            violations.append({
                "family": "B",
                "subtype": "missing_from_S",
                "count_missing": len(missing),
            })

    ok = (len(violations) == 0)
    return ok, violations


def pages_from_dimacs(m: int, model: List[int]) -> List[List[int]]:
    """Decode DIMACS model: var = 1 + x * |W| + w."""
    n = 2 * m - 2
    num_W = len(get_W(n))
    pages: List[List[int]] = [[] for _ in range(n)]
    pos_vars = set(v for v in model if v > 0)
    for x in range(n):
        for w in range(num_W):
            v = 1 + x * num_W + w
            if v in pos_vars:
                pages[x].append(w)
    return pages


def run_self_tests(ctl_file: str, classes_file: str) -> None:
    """Run self-tests (s1), (s2), (s3)."""
    import random
    print("=== SELF-TEST (s1): Check all control instances ===")
    if not os.path.exists(ctl_file):
        sys.exit(f"Control file not found: {ctl_file}")

    family_counts: Dict[str, int] = {}
    family_accepted: Dict[str, int] = {}
    family_rejected: Dict[str, int] = {}
    all_instances = []

    with open(ctl_file, "r") as f:
        for line_no, line in enumerate(f):
            if not line.strip():
                continue
            row = json.loads(line)
            g = row["graph"]
            family_counts[g] = family_counts.get(g, 0) + 1
            ok, viols = check(row["m"], row["mu"], row["nu"], row["pages"])
            if ok:
                family_accepted[g] = family_accepted.get(g, 0) + 1
            else:
                family_rejected[g] = family_rejected.get(g, 0) + 1
                print(f"FAILED (s1) on line {line_no} (graph {g}): {viols[:3]}")
            all_instances.append(row)

    total_instances = len(all_instances)
    total_acc = sum(family_accepted.values())
    total_rej = sum(family_rejected.values())
    print(f"Total control instances tested: {total_instances}")
    print(f"Total accepted: {total_acc}, Total rejected: {total_rej}")
    for g in sorted(family_counts.keys()):
        print(f"  Family {g}: {family_accepted.get(g, 0)}/{family_counts[g]} accepted ({family_rejected.get(g, 0)} rejected)")
    assert total_rej == 0, f"Expected 0 rejections in (s1), got {total_rej}"
    print("(s1) PASSED: All control instances accepted with 0 rejections.\n")

    print("=== SELF-TEST (s2): 1,000 one-flip mutations ===")
    rng = random.Random(42)
    sample_indices = [rng.randint(0, total_instances - 1) for _ in range(1000)]
    mut_rejected = 0
    mut_accepted = 0
    fam_viols_count: Dict[str, int] = {}

    for trial, idx in enumerate(sample_indices):
        inst = all_instances[idx]
        m = inst["m"]
        n = 2 * m - 2
        num_W = len(get_W(n))
        orig_pages = inst["pages"]
        # Copy pages
        mut_pages = [list(p) for p in orig_pages]
        # Choose random x in 0..n-1 and random w in 0..num_W-1
        rx = rng.randint(0, n - 1)
        rw = rng.randint(0, num_W - 1)
        if rw in mut_pages[rx]:
            mut_pages[rx].remove(rw)
        else:
            mut_pages[rx].append(rw)

        ok, viols = check(m, inst["mu"], inst["nu"], mut_pages)
        if not ok:
            mut_rejected += 1
            for v in viols:
                fam = v["family"]
                fam_viols_count[fam] = fam_viols_count.get(fam, 0) + 1
        else:
            mut_accepted += 1
            print(f"MUTATION ESCAPED REJECTION on trial {trial}: inst {idx}, flip ({rx}, {rw})")

    print(f"Mutations tested: 1000")
    print(f"Mutations rejected: {mut_rejected}/1000")
    print(f"Mutations accepted: {mut_accepted}/1000")
    print(f"Violation families triggered across mutations: {fam_viols_count}")
    assert mut_rejected == 1000, f"Expected 1000/1000 rejected, got {mut_rejected}"
    print("(s2) PASSED: 1,000/1,000 one-flip mutations rejected.\n")

    print("=== SELF-TEST (s3): Class 7 (m = 7) R and N matrices ===")
    with open(classes_file, "r") as f:
        classes = json.load(f)
    cls7 = next(c for c in classes if c["id"] == 7)
    mu7 = cls7["mu"]
    nu7 = cls7["nu"]
    m7 = 7
    n7 = 2 * m7 - 2
    R7 = compute_R(n7, mu7, nu7)
    N7 = compute_N(n7, mu7, nu7)

    R_row_sums = [sum(row) for row in R7]
    R_col_sums = [sum(R7[i][j] for i in range(n7)) for j in range(n7)]
    N_row_sums = [sum(row) for row in N7]
    N_col_sums = [sum(N7[i][j] for i in range(n7)) for j in range(n7)]

    print(f"Class 7 mu: {mu7}")
    print(f"Class 7 nu: {nu7}")
    print("Matrix R (12x12):")
    for row in R7:
        print("  " + " ".join(f"{x:2d}" for x in row))
    print(f"R row sums: {R_row_sums}")
    print(f"R col sums: {R_col_sums}")

    print("Matrix N (12x12):")
    for row in N7:
        print("  " + " ".join(f"{x:2d}" for x in row))
    print(f"N row sums: {N_row_sums}")
    print(f"N col sums: {N_col_sums}")
    print("(s3) PASSED: R and N computed and printed successfully.\n")


def main() -> None:
    parser = argparse.ArgumentParser(description="Check page assignment for C3b line.")
    parser.add_argument("--json", type=str, help="Path to JSON file with {m, mu, nu, pages}")
    parser.add_argument("--jsonl", type=str, help="Path to JSONL file from runner")
    parser.add_argument("--id", type=int, help="Star id for --jsonl mode")
    parser.add_argument("--classes", type=str,
                        default=os.path.expanduser("~/conway_scratch/isolated_line_20261104/kempty_classes.json"),
                        help="Path to kempty_classes.json")
    parser.add_argument("--self-test", action="store_true", help="Run self-tests (s1), (s2), (s3)")
    parser.add_argument("--ctl-file", type=str,
                        default=os.path.expanduser("~/conway_scratch/c3b_20261104/h3_audit/ctl_pages.jsonl"),
                        help="Path to ctl_pages.jsonl for self-test")
    args = parser.parse_args()

    if args.self_test:
        run_self_tests(args.ctl_file, args.classes)
        return

    if args.json:
        with open(args.json, "r") as f:
            data = json.load(f)
        m = data["m"]
        mu = data["mu"]
        nu = data["nu"]
        pages = data["pages"]
    elif args.jsonl:
        if args.id is None:
            sys.exit("Error: --id required when using --jsonl")
        with open(args.classes, "r") as f:
            classes = json.load(f)
        cls_dict = {c["id"]: c for c in classes}
        if args.id not in cls_dict:
            sys.exit(f"Error: star id {args.id} not found in classes")
        cls_info = cls_dict[args.id]
        mu = cls_info["mu"]
        nu = cls_info["nu"]
        m = 7

        found_row = None
        with open(args.jsonl, "r") as f:
            for line in f:
                if not line.strip():
                    continue
                row = json.loads(line)
                row_id = row.get("id", row.get("star"))
                if row_id == args.id:
                    found_row = row
                    break
        if not found_row:
            sys.exit(f"Error: row with id {args.id} not found in {args.jsonl}")

        if "pages" in found_row:
            pages = found_row["pages"]
        elif "model" in found_row:
            pages = pages_from_dimacs(m, found_row["model"])
        elif "solution" in found_row:
            pages = pages_from_dimacs(m, found_row["solution"])
        elif "assignment" in found_row:
            pages = pages_from_dimacs(m, found_row["assignment"])
        else:
            sys.exit(f"Error: could not find pages or model in row {args.id}")
    else:
        sys.exit("Error: specify either --json or (--jsonl and --id)")

    ok, violations = check(m, mu, nu, pages)
    print(f"ACCEPTED: {ok}")
    print(f"VIOLATIONS: {len(violations)}")
    if violations:
        fam_counts: Dict[str, int] = {}
        for v in violations:
            fam = v["family"]
            fam_counts[fam] = fam_counts.get(fam, 0) + 1
        print("Violation breakdown by family:", fam_counts)
        print("First 5 violations:")
        for v in violations[:5]:
            print(" ", v)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
