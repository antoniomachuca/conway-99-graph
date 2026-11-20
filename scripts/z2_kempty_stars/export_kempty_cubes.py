#!/usr/bin/env python3
r"""
scripts/z2_kempty_stars/export_kempty_cubes.py

Requirement R2: Subcube CNF Generator for K = empty (Cube 0)
under the edge-0 symmetry-breaking star-orbit decomposition.

Mathematical Specification:
1. Canonical pair index:
   k = a * (83 - a) // 2 + (b - a - 1) for 0 <= a < b < 42.
2. Primary quotient variables:
   P(a, b) = 2k + 1 (odd, in [1, 1721])
   B(a, b) = 2k + 2 (even, in [2, 1722])
3. Map (\mu_0, \tilde{\nu}_0) on N_0 = {0, ..., 11} to Q(o, w) in {0, 1, 2}
   for all 66 pairs 0 <= o < w < 12:
   X[rep(o)][rep(w)] = [w == \mu_0(o)]
   X[rep(o)][flip84(rep(w))] = [w == \tilde{\nu}_0(o)]
   Q(o, w) = X[rep(o)][rep(w)] + X[rep(o)][flip84(rep(w))].
4. Emit unit clauses for the 66 pairs:
   - Q = 2 => +P, -B
   - Q = 1 => -P, +B
   - Q = 0 => -P, -B
5. Modular subcube generator:
   Streams `qall_even.cnf`, injects the 21 K = empty negative units
   [-P(2c, 2c+1)] for c = 0..20, and appends the star unit clauses.
"""
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple, Union
import argparse
import os
import subprocess
import sys

# Add parent directories to sys.path
HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
sys.path.insert(0, str(REPO_ROOT))

from scripts.z2_kempty_stars.star_classes import (
    StarClass,
    enumerate_canonical_star_classes,
)

Z2CNFQUOTIENT_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "z2cnfquotient"
DEFAULT_BASE_CNF_DIR = Path("/tmp/kempty_base")
DEFAULT_BASE_CNF_PATH = DEFAULT_BASE_CNF_DIR / "qall_even.cnf"


def pair_idx(a: int, b: int) -> int:
    """Canonical pair index in [0, 860] for unordered pair {a, b} in Fin 42.

    Formula matches Conway/Z2CnfQuotient.lean pairIdx:
    a * (83 - a) // 2 + (b - a - 1) for a < b.
    """
    if a == b:
        raise ValueError(f"Diagonal pair a == b == {a} has no pair index")
    if a > b:
        a, b = b, a
    return a * (83 - a) // 2 + (b - a - 1)


def p_var(a: int, b: int) -> int:
    """DIMACS variable ID for P(a, b) (indicator for Q(a, b) = 2). Odd in [1, 1721]."""
    return 2 * pair_idx(a, b) + 1


def b_var(a: int, b: int) -> int:
    """DIMACS variable ID for B(a, b) (indicator for Q(a, b) = 1). Even in [2, 1722]."""
    return 2 * pair_idx(a, b) + 2


def k_empty_units() -> List[int]:
    """Return the 21 negative unit clauses enforcing K = empty.

    [-P(2c, 2c+1)] for c in {0, ..., 20}.
    """
    return [-p_var(2 * c, 2 * c + 1) for c in range(21)]


def star_to_quotient_matrix(star_class: Union[StarClass, Dict[str, Any]]) -> Dict[Tuple[int, int], int]:
    """Compute Q(o, w) in {0, 1, 2} for all 66 pairs 0 <= o < w < 12.

    Formula:
    u = o, v = w in {0, ..., 11}.
    X[rep(o)][rep(w)] = [v == mu_0(u)]
    X[rep(o)][flip84(rep(w))] = [v == nu_0(u)]
    Q(o, w) = X_rep + X_flip.
    """
    mu = star_class.mu_canon if hasattr(star_class, "mu_canon") else star_class["mu_canon"]
    nu = star_class.nu_canon if hasattr(star_class, "nu_canon") else star_class["nu_canon"]

    n = len(mu)
    Q: Dict[Tuple[int, int], int] = {}
    for o in range(n):
        for w in range(o + 1, n):
            u, v = o, w
            x_rep = 1 if v == mu[u] else 0
            x_flip = 1 if v == nu[u] else 0
            Q[(o, w)] = x_rep + x_flip
    return Q


def star_to_unit_clauses(
    star_class: Union[StarClass, Dict[str, Any]],
    deduplicate_mate_p: bool = False,
) -> List[List[int]]:
    """Emit unit clauses on P and B variables for all 66 pairs among edge-0 orbits.

    Each pair (o, w) produces two unit clauses:
    - Q(o, w) = 2 => [+P, -B]
    - Q(o, w) = 1 => [-P, +B]
    - Q(o, w) = 0 => [-P, -B]

    If deduplicate_mate_p is True, omits the -P clause on the 6 mate pairs
    (2c, 2c+1) (c = 0..5), since it is already included in the 21 K=empty units.
    Total units: 132 clauses (or 126 clauses if deduplicated).
    """
    Q = star_to_quotient_matrix(star_class)
    units: List[List[int]] = []

    for (o, w), q in sorted(Q.items()):
        p = p_var(o, w)
        b = b_var(o, w)
        is_mate = (o // 2 == w // 2)

        if q == 2:
            units.append([p])
            units.append([-b])
        elif q == 1:
            if not (deduplicate_mate_p and is_mate):
                units.append([-p])
            units.append([b])
        elif q == 0:
            if not (deduplicate_mate_p and is_mate):
                units.append([-p])
            units.append([-b])
        else:
            raise ValueError(f"Invalid Q value {q} for pair ({o}, {w})")

    return units


def ensure_base_cnf(base_cnf_path: Optional[Union[str, Path]] = None) -> Path:
    """Ensure qall_even.cnf is present, generating it via z2cnfquotient if needed."""
    if base_cnf_path is not None:
        p = Path(base_cnf_path)
        if p.is_file():
            return p

    # Check standard local paths
    candidates = [
        DEFAULT_BASE_CNF_PATH,
        REPO_ROOT / "scratch" / "qall_even.cnf",
        REPO_ROOT / "qall_even.cnf",
    ]
    for cand in candidates:
        if cand.is_file():
            return cand

    # Generate via z2cnfquotient
    DEFAULT_BASE_CNF_DIR.mkdir(parents=True, exist_ok=True)
    if not Z2CNFQUOTIENT_BIN.is_file():
        raise FileNotFoundError(
            f"z2cnfquotient binary not found at {Z2CNFQUOTIENT_BIN}. "
            "Run 'lake build z2cnfquotient' first."
        )

    print(f"Generating base CNF with {Z2CNFQUOTIENT_BIN} into {DEFAULT_BASE_CNF_DIR}...", flush=True)
    res = subprocess.run([str(Z2CNFQUOTIENT_BIN), str(DEFAULT_BASE_CNF_DIR)], capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"z2cnfquotient failed (code {res.returncode}): {res.stderr}")

    if not DEFAULT_BASE_CNF_PATH.is_file():
        raise FileNotFoundError(f"Expected {DEFAULT_BASE_CNF_PATH} after running z2cnfquotient")

    return DEFAULT_BASE_CNF_PATH


def export_subcube(
    base_cnf_path: Union[str, Path],
    star_class: Union[StarClass, Dict[str, Any]],
    out_path: Union[str, Path],
    deduplicate_mate_p: bool = True,
) -> int:
    """Stream base CNF, inject 21 K=empty negative units, append star units, write out_path.

    Returns the total number of clauses written.
    """
    base_p = Path(base_cnf_path)
    out_p = Path(out_path)
    out_p.parent.mkdir(parents=True, exist_ok=True)

    k_units = k_empty_units()  # 21 negative unit clauses
    s_units = star_to_unit_clauses(star_class, deduplicate_mate_p=deduplicate_mate_p)
    new_units: List[int] = k_units + [c[0] for c in s_units]

    total_clauses = 0
    header_written = False

    with open(base_p, "r", encoding="ascii") as fin, open(out_p, "w", encoding="ascii") as fout:
        for line in fin:
            if not header_written and line.startswith("p cnf "):
                parts = line.split()
                nvars = int(parts[2])
                orig_clauses = int(parts[3])
                total_clauses = orig_clauses + len(new_units)
                fout.write(f"p cnf {nvars} {total_clauses}\n")
                header_written = True
            elif line.startswith("c ") or not line.strip():
                fout.write(line)
            else:
                fout.write(line)

        # Append K=empty and star units
        for lit in new_units:
            fout.write(f"{lit} 0\n")

    return total_clauses


def main():
    parser = argparse.ArgumentParser(description="Export K=empty Star-Orbit Subcubes to DIMACS CNF.")
    parser.add_argument("--class-id", type=int, default=None, help="Specific star class ID (0..3131)")
    parser.add_argument("--classes", type=str, default="0", help="Comma-separated IDs or range '0-9'")
    parser.add_argument("--base-cnf", type=str, default=None, help="Path to base qall_even.cnf")
    parser.add_argument("--outdir", type=str, default="/tmp/kempty_subcubes", help="Output directory")
    args = parser.parse_args()

    base_cnf = ensure_base_cnf(args.base_cnf)
    all_classes = enumerate_canonical_star_classes()
    outdir = Path(args.outdir)
    outdir.mkdir(parents=True, exist_ok=True)

    target_ids: List[int] = []
    if args.class_id is not None:
        target_ids = [args.class_id]
    elif "-" in args.classes:
        start, end = map(int, args.classes.split("-"))
        target_ids = list(range(start, end + 1))
    else:
        target_ids = [int(x) for x in args.classes.split(",") if x.strip()]

    print(f"Base CNF: {base_cnf}")
    print(f"Exporting {len(target_ids)} subcubes to {outdir}...")

    for cid in target_ids:
        if cid < 0 or cid >= len(all_classes):
            print(f"Skipping out-of-bounds class ID {cid}")
            continue
        sc = all_classes[cid]
        out_file = outdir / f"kempty_star_{cid:04d}.cnf"
        n_clauses = export_subcube(base_cnf, sc, out_file)
        print(f"  Class {cid:04d}: wrote {out_file.name} ({n_clauses} clauses)")

    print("Subcube export complete.")


if __name__ == "__main__":
    main()
