"""
Generate Probe B0 instances (L = empty) for r00..r07.
For each non-K edge pair {e1, e2}, adds:
-oL(e1, e2) 0
-oL(e2, e1) 0
"""

import sys
from pathlib import Path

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
)

B0_DIR = SCRATCH_DIR / "b0"


def generate_b0_for_type(r: int) -> Path:
    B0_DIR.mkdir(parents=True, exist_ok=True)
    out_path = B0_DIR / f"Z2K2_r{r:02d}_b0.cnf"

    k_edges = set(K_TYPES[r])
    non_k_pairs = [c for c in range(21) if c not in k_edges]
    # For each non-K pair, 2 negative unit clauses
    extra_units = []
    for c in non_k_pairs:
        e1, e2 = EDGE_PAIRS[c]
        v12 = PAIR_TO_OL_VAR[(e1, e2)]
        v21 = PAIR_TO_OL_VAR[(e2, e1)]
        extra_units.append(f"-{v12} 0\n")
        extra_units.append(f"-{v21} 0\n")

    base_units_count = UNITS_COUNT[r]
    total_clauses = BASE_PLUS_CUT_COUNT + base_units_count + len(extra_units)

    print(f"Generating r{r:02d}: |K|={len(k_edges)}, non-K pairs={len(non_k_pairs)}, extra units={len(extra_units)}, total clauses={total_clauses}")

    # Determine base units source
    if r == 0:
        # 203 clauses from Z2KE_c0_s2_units.cnf
        src_units_file = KTYPE_V2_DIR / "Z2KE_c0_s2_units.cnf"
        with open(src_units_file, "r") as f:
            base_unit_lines = [line for line in f if line.strip() and not line.startswith("c")][:203]
        assert len(base_unit_lines) == 203, f"Expected 203 units, got {len(base_unit_lines)}"
    else:
        src_units_file = KTYPE_V2_DIR / f"Z2K2_r{r:02d}_units.cnf"
        with open(src_units_file, "r") as f:
            base_unit_lines = [line for line in f if line.strip() and not line.startswith("c")]
        assert len(base_unit_lines) == base_units_count, f"Expected {base_units_count} units, got {len(base_unit_lines)}"

    with open(out_path, "w") as out_f:
        # Header
        out_f.write(f"p cnf {NVARS} {total_clauses}\n")
        # Base clauses
        with open(Z2K_BASE, "r") as f:
            for line in f:
                if line.strip() and not line.startswith("c") and not line.startswith("p"):
                    out_f.write(line)
        # Cut tail clauses
        with open(CUT_TAIL_V2, "r") as f:
            for line in f:
                if line.strip() and not line.startswith("c") and not line.startswith("p"):
                    out_f.write(line)
        # Base units
        for line in base_unit_lines:
            out_f.write(line if line.endswith("\n") else line + "\n")
        # Extra B0 units
        for line in extra_units:
            out_f.write(line)

    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")
    return out_path


def main():
    for r in range(8):
        generate_b0_for_type(r)


if __name__ == "__main__":
    main()
