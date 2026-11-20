#!/usr/bin/env python3
"""B_K symmetry-tree leaves (2026-11-20): 16 level-6 orbit reps and 20 all-negative S1 leaves.
Base = Z2K_base + cut_tail_v2 + Z2K2_r07_units (no bk0 units); cube = the listed literals."""
import json, concurrent.futures, run_r07_proved as R
base = open("Z2K_base.cnf").readlines() + open("cut_tail_v2.cnf").readlines() + open("Z2K2_r07_units.cnf").readlines()
cubes = json.load(open("bkt_cubes.json"))
with concurrent.futures.ThreadPoolExecutor(max_workers=12) as ex:
    futs = [ex.submit(R.run_solve_and_verify, lid, lits, base, 900, "cadical") for lid, lits in cubes]
    for fu in concurrent.futures.as_completed(futs):
        r = fu.result(); print(r, flush=True)
print("[BKT DONE]", flush=True)
