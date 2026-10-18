"""Track F: core check of cube leaf A2_0037 (Z2_c2_s2 + 37 cube units), EXPLORED tooling.

Every clause of the drat-trim core must occur in Z2_c2_s2.cnf (fresh Lean export) or be one
of the 37 cube units (recomputed by `lake env lean` in trackA_cube37.out.txt), and the core
alone must be UNSAT (DPLL from trackA_core_check.py).
Usage: check.py Z2_c2_s2.cnf A2_0037.core.cnf
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from trackA_core_check import clauses, sat  # noqa: E402

CUBE = [-29405, 29406, -36715, -36716, -36717, -36718, -36719, -36720, -36733, -36734, -36735,
        -36736, -36737, -36738, -36739, -36740, -36741, -36742, -36754, -36755, -36756, -36757,
        -36758, -36759, -36760, -36769, -36770, -36771, -36772, -36773, -36774, -36781, -36782,
        -36783, -36784, -36789, -36790]

base = set(clauses(sys.argv[1]))
units = {frozenset([l]) for l in CUBE}
core = clauses(sys.argv[2])
inb = sum(c in base for c in core)
inu = sum(c in units and c not in base for c in core)
missing = [sorted(c) for c in core if c not in base and c not in units]
unsat = not sat(core)
print(f"core clauses {len(core)}: in base {inb}, cube units only {inu}, missing {len(missing)}")
print(f"core UNSAT: {unsat}")
sys.exit(0 if unsat and not missing else 1)
