"""
Screen all 8 Probe B0 instances with Kissat --conflicts=0.
"""

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent))

from scripts.z2_ta_split.constants import SCRATCH_DIR
from scripts.z2_ta_split.generate_b0 import generate_b0_for_type
from scripts.z2_ta_split.solver_runner import run_zero_conflict_screen

B0_DIR = SCRATCH_DIR / "b0"
RESULTS_FILE = SCRATCH_DIR / "b0_screening_results.json"


def main():
    results = {}
    print("=== STARTING ZERO-CONFLICT SCREENING FOR PROBE B0 (r00..r07) ===")
    for r in range(8):
        cnf_path = B0_DIR / f"Z2K2_r{r:02d}_b0.cnf"
        if not cnf_path.exists():
            print(f"Generating {cnf_path}...")
            generate_b0_for_type(r)

        print(f"Screening r{r:02d} ({cnf_path.name})...")
        res = run_zero_conflict_screen(cnf_path)
        print(f"  Result r{r:02d}: Status={res['status']}, Exit={res['exit_code']}, Time={res['elapsed_sec']:.2f}s, Props={res['propagations']}")
        results[f"r{r:02d}"] = {
            "type": r,
            "cnf": str(cnf_path),
            "status": res["status"],
            "exit_code": res["exit_code"],
            "elapsed_sec": res["elapsed_sec"],
            "propagations": res["propagations"],
            "conflicts": res["conflicts"],
            "decisions": res["decisions"],
        }

    with open(RESULTS_FILE, "w") as f:
        json.dump(results, f, indent=2)
    print(f"Screening results saved to {RESULTS_FILE}")


if __name__ == "__main__":
    main()
