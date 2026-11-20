"""
Probe B1 generator and runner (Requirement R3).
For types where Probe B0 passes (>= 80% UNSAT verified with DRAT):
Run Probe B1 on the Stab(K) orbits of ordered non-K pairs.
For each orbit rep (e, s), add units:
  oL e s (positive)
  ¬oL s e (negative)
Total instances across r00..r07: 40 instances.
"""

import json
import sys
from pathlib import Path
from typing import List, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent))

from scripts.z2_ta_split.constants import (
    NVARS,
    SCRATCH_DIR,
    KTYPE_V2_DIR,
    Z2K_BASE,
    CUT_TAIL_V2,
    EDGE_PAIRS,
    PAIR_TO_OL_VAR,
    K_TYPES,
    BASE_PLUS_CUT_COUNT,
    UNITS_COUNT,
    STAB_K_ORBITS,
)

B1_DIR = SCRATCH_DIR / "b1"


def generate_b1_instance(r: int, orbit_idx: int, rep: Tuple[int, int]) -> Path:
    """Generate a single B1 instance for type r and orbit representative (e, s)."""
    B1_DIR.mkdir(parents=True, exist_ok=True)
    e, s = rep
    v_es = PAIR_TO_OL_VAR[(e, s)]
    v_se = PAIR_TO_OL_VAR[(s, e)]

    out_path = B1_DIR / f"Z2K2_r{r:02d}_b1_o{orbit_idx}_{e}_{s}.cnf"

    # Units to add: oL(e, s) = +v_es, ¬oL(s, e) = -v_se
    b1_units = [f"{v_es} 0\n", f"-{v_se} 0\n"]
    base_units_count = UNITS_COUNT[r]
    total_clauses = BASE_PLUS_CUT_COUNT + base_units_count + len(b1_units)

    if r == 0:
        src_units_file = KTYPE_V2_DIR / "Z2KE_c0_s2_units.cnf"
        with open(src_units_file, "r") as f:
            base_unit_lines = [line for line in f if line.strip() and not line.startswith("c")][:203]
    else:
        src_units_file = KTYPE_V2_DIR / f"Z2K2_r{r:02d}_units.cnf"
        with open(src_units_file, "r") as f:
            base_unit_lines = [line for line in f if line.strip() and not line.startswith("c")]

    with open(out_path, "w") as out_f:
        out_f.write(f"p cnf {NVARS} {total_clauses}\n")
        with open(Z2K_BASE, "r") as f:
            for line in f:
                if line.strip() and not line.startswith("c") and not line.startswith("p"):
                    out_f.write(line)
        with open(CUT_TAIL_V2, "r") as f:
            for line in f:
                if line.strip() and not line.startswith("c") and not line.startswith("p"):
                    out_f.write(line)
        for line in base_unit_lines:
            out_f.write(line if line.endswith("\n") else line + "\n")
        for line in b1_units:
            out_f.write(line)

    return out_path


def generate_all_b1_for_type(r: int) -> List[Path]:
    orbits = STAB_K_ORBITS[r]
    paths = []
    for idx, rep in enumerate(orbits):
        p = generate_b1_instance(r, idx, rep)
        paths.append(p)
    return paths


if __name__ == "__main__":
    for r in range(8):
        paths = generate_all_b1_for_type(r)
        print(f"Generated {len(paths)} B1 instances for r{r:02d}")
