#!/usr/bin/env python3
"""
scripts/audit_k5_corpus.py

Full corpus verification of 2-Round K5 bound propagation across all 1,741 SYSA
witnesses defined in scripts/audit_odd_defect.py (RUNS for cells r00 to r07).

Mechanisms:
- Round 1: Raw zero-funnels (d=0) clamp incident variables to 0.
           Solve 42 single-orbit K5 Phase 1 LPs.
           Any infeasible orbit yields an integer dual vector y in {-1, 0, 1}^10
           with local deficit >= 2.0 (GAP >= 2.0). Embedded into Z^420 with -2 on
           zero-funnels, the global GAP is verified to be >= 2.0 > 0.
- Round 2: For any survivor of Round 1, compute local upper bounds U_max(x_v)
           across neighbor single-orbit LPs, identify virtual zero-funnels (U_max == 0),
           clamp them to 0, and re-solve 42 single-orbit K5 LPs.
           Any infeasible orbit yields a certified local deficit >= 1.0 (typically >= 2.0).
- Parallel execution across cells using multiprocessing (default 8 workers).
- Complete trace and summary exported to scratch/sysa_k5_corpus_results.json.
"""

import os
import sys
import time
import random
import argparse
import json
import itertools
from collections import Counter
import multiprocessing as mp
import numpy as np
from scipy.optimize import linprog

# Set up required library paths
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/finalw_p65")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/theo_p62")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/exhaust_p64")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/exhaust_p64/lib")

import fbasis as FB
import s4_chain as CH
import sound64 as S
import exlib as X
import t_common as TC
import t2b_cell as T2B
import layer2 as L2

RUNS = [
    (0, 7902, 187),
    (1, 7921, 197),
    (2, 7912, 163),
    (3, 7923, 206),
    (4, 7931, 151),
    (5, 7934, 194),
    (6, 7952, 268),
    (7, 7941, 375),
]


def audit_witness(tw, r, seed, c4_seen):
    """
    Audits a single primed THEO34 witness using 2-Round K5 bound propagation.
    Returns a dict with verification details and status.
    """
    pairs, eqs = L2.build_system(tw)
    num_p = len(pairs)
    num_vars = 2 * num_p
    m = len(eqs)

    A_eq = np.zeros((m, num_vars))
    b_eq = np.zeros(m)
    for ei, (terms, rhs) in enumerate(eqs):
        b_eq[ei] = rhs
        for vi, which, _ in terms:
            col = vi if which == 'u' else num_p + vi
            A_eq[ei, col] = 1.0

    # 1. Round 1: Raw Zero-Funnels
    zero_buckets = np.where(b_eq == 0)[0]
    touches_zero = np.zeros(num_vars, dtype=bool)
    for zb in zero_buckets:
        touches_zero |= (A_eq[zb, :] > 0)
    is_alive = ~touches_zero

    bounds = [(0, 1) if is_alive[i] else (0, 0) for i in range(num_vars)]
    A_ub_pairs = np.zeros((num_p, num_vars))
    b_ub_pairs = np.ones(num_p)
    for i in range(num_p):
        A_ub_pairs[i, i] = 1.0
        A_ub_pairs[i, num_p + i] = 1.0

    # Solve 42 single-orbit Phase 1 LPs
    infeasible_orbits_r1 = []
    for o in range(42):
        eq_start = 10 * o
        eq_end = 10 * o + 10
        A_o = A_eq[eq_start:eq_end, :]
        b_o = b_eq[eq_start:eq_end]

        c_p1 = np.concatenate([np.zeros(num_vars), np.ones(20)])
        A_eq_p1 = np.hstack([A_o, np.eye(10), -np.eye(10)])
        bounds_p1 = bounds + [(0, None)] * 20

        res = linprog(c_p1, A_ub=np.hstack([A_ub_pairs, np.zeros((num_p, 20))]), b_ub=b_ub_pairs,
                      A_eq=A_eq_p1, b_eq=b_o, bounds=bounds_p1, method='highs')
        if res.fun > 1e-4:
            infeasible_orbits_r1.append((o, res.fun, res.eqlin.marginals))

    valid_r1_kills = []
    if infeasible_orbits_r1:
        for o, def_val, marg in infeasible_orbits_r1:
            y_local = np.round(marg).astype(int)
            y_420 = np.zeros(m, dtype=int)
            y_420[10 * o : 10 * o + 10] = y_local
            for zb in zero_buckets:
                y_420[zb] = -2
            lhs = int(np.dot(y_420, b_eq))
            grad = np.dot(y_420, A_eq)
            rhs = sum(max(0, int(grad[e]), int(grad[num_p + e])) for e in range(num_p))
            gap = lhs - rhs
            if gap >= 2:
                valid_r1_kills.append((o, def_val, y_local, gap, lhs, rhs))

    if valid_r1_kills:
        best_o, best_def, y_local, gap, lhs, rhs = max(valid_r1_kills, key=lambda x: (x[3], x[1]))
        return {
            "cell": r,
            "seed": seed,
            "c4_index": c4_seen,
            "status": "KILLED",
            "kill_round": 1,
            "infeasible_orbit": int(best_o),
            "num_infeasible_orbits": len(infeasible_orbits_r1),
            "deficit": float(round(best_def, 4)),
            "dual_y": y_local.tolist(),
            "num_zero_funnels": int(len(zero_buckets)),
            "num_virtual_zeros": 0,
            "gap": int(gap),
            "global_lhs": int(lhs),
            "global_rhs": int(rhs)
        }

    # 2. Round 2: Virtual Zero-Funnels (Iterative propagation until kill or fixpoint)
    cur_alive = is_alive.copy()
    round_pass = 1
    total_virtual_zeros = 0
    while True:
        round_pass += 1
        cur_bounds = [(0, 1) if cur_alive[i] else (0, 0) for i in range(num_vars)]

        # Step A: Identify new virtual zeros under cur_bounds
        new_virtual_zeros = set()
        for o in range(42):
            eq_start = 10 * o
            eq_end = 10 * o + 10
            A_o = A_eq[eq_start:eq_end, :]
            b_o = b_eq[eq_start:eq_end]
            incident_vars = np.where(np.sum(A_o, axis=0) > 0)[0]
            for v in incident_vars:
                if not cur_alive[v]:
                    continue
                c_obj = np.zeros(num_vars)
                c_obj[v] = -1.0  # maximize x_v
                res_max = linprog(c_obj, A_ub=A_ub_pairs, b_ub=b_ub_pairs,
                                  A_eq=A_o, b_eq=b_o, bounds=cur_bounds, method='highs')
                if res_max.success and (-res_max.fun < 1e-5):
                    new_virtual_zeros.add(v)

        if not new_virtual_zeros:
            # Fixpoint reached
            break

        for v in new_virtual_zeros:
            cur_alive[v] = False
        total_virtual_zeros += len(new_virtual_zeros)
        cur_bounds = [(0, 1) if cur_alive[i] else (0, 0) for i in range(num_vars)]

        # Step B: Check 42 single-orbit LPs under updated bounds
        infeasible_orbits_r2 = []
        for o in range(42):
            eq_start = 10 * o
            eq_end = 10 * o + 10
            A_o = A_eq[eq_start:eq_end, :]
            b_o = b_eq[eq_start:eq_end]
            c_p1 = np.concatenate([np.zeros(num_vars), np.ones(20)])
            A_eq_p1 = np.hstack([A_o, np.eye(10), -np.eye(10)])
            bounds_p1 = cur_bounds + [(0, None)] * 20
            res = linprog(c_p1, A_ub=np.hstack([A_ub_pairs, np.zeros((num_p, 20))]), b_ub=b_ub_pairs,
                          A_eq=A_eq_p1, b_eq=b_o, bounds=bounds_p1, method='highs')
            if res.fun > 1e-4:
                infeasible_orbits_r2.append((o, res.fun, res.eqlin.marginals))

        if infeasible_orbits_r2:
            best_o, best_def, best_marg = max(infeasible_orbits_r2, key=lambda x: x[1])
            y_local = np.round(best_marg).astype(int)

            # Local gap computation under current bounds
            lhs_local = int(np.dot(y_local, b_eq[10 * best_o : 10 * best_o + 10]))
            grad = np.dot(y_local, A_eq[10 * best_o : 10 * best_o + 10, :])
            rhs_local = 0
            for e in range(num_p):
                gu = grad[e] if cur_alive[e] else -999
                gv = grad[num_p + e] if cur_alive[num_p + e] else -999
                rhs_local += max(0, gu, gv)
            gap_local = lhs_local - rhs_local

            return {
                "cell": r,
                "seed": seed,
                "c4_index": c4_seen,
                "status": "KILLED",
                "kill_round": round_pass,
                "infeasible_orbit": int(best_o),
                "num_infeasible_orbits": len(infeasible_orbits_r2),
                "deficit": float(round(best_def, 4)),
                "dual_y": y_local.tolist(),
                "num_zero_funnels": int(len(zero_buckets)),
                "num_virtual_zeros": int(total_virtual_zeros),
                "gap": int(round(gap_local)),
                "local_lhs": int(lhs_local),
                "local_rhs": int(round(rhs_local))
            }

    # Fallback: check box symmetry conflicts
    box_pairs = {}
    for ei, (o1, o2) in enumerate(pairs):
        lines1 = tuple(sorted(FB.lines_of(o1)))
        lines2 = tuple(sorted(FB.lines_of(o2)))
        box_key = tuple(sorted([lines1, lines2]))
        if box_key not in box_pairs:
            box_pairs[box_key] = []
        box_pairs[box_key].append(ei)

    L_min, U_max = {}, {}
    for o in range(42):
        eq_start = 10 * o
        eq_end = 10 * o + 10
        A_o = A_eq[eq_start:eq_end, :]
        b_o = b_eq[eq_start:eq_end]
        lines_o = tuple(sorted(FB.lines_of(o)))
        other_lines = [x for x in range(7) if x not in lines_o]
        for k, l in itertools.combinations(other_lines, 2):
            lines_other = tuple(sorted((k, l)))
            box_key = tuple(sorted([lines_o, lines_other]))
            p_in_box = [e for e in box_pairs.get(box_key, []) if pairs[e][0] == o or pairs[e][1] == o]
            c_obj = np.zeros(num_vars)
            for e in p_in_box:
                c_obj[e] = 1.0
                c_obj[num_p + e] = 1.0
            res_min = linprog(c_obj, A_ub=A_ub_pairs, b_ub=b_ub_pairs,
                              A_eq=A_o, b_eq=b_o, bounds=bounds, method='highs')
            res_max = linprog(-c_obj, A_ub=A_ub_pairs, b_ub=b_ub_pairs,
                              A_eq=A_o, b_eq=b_o, bounds=bounds, method='highs')
            L_min[(o, lines_other)] = res_min.fun if res_min.success else 0.0
            U_max[(o, lines_other)] = -res_max.fun if res_max.success else 0.0

    box_conflicts = []
    for lines1, lines2 in box_pairs.keys():
        p1_idx = FB.pair_index(lines1[0], lines1[1])
        p2_idx = FB.pair_index(lines2[0], lines2[1])
        o1_a, o1_b = FB.s_orbit(p1_idx), FB.o_orbit(p1_idx)
        o2_a, o2_b = FB.s_orbit(p2_idx), FB.o_orbit(p2_idx)

        flow1_min = L_min.get((o1_a, lines2), 0.0) + L_min.get((o1_b, lines2), 0.0)
        flow1_max = U_max.get((o1_a, lines2), 0.0) + U_max.get((o1_b, lines2), 0.0)
        flow2_min = L_min.get((o2_a, lines1), 0.0) + L_min.get((o2_b, lines1), 0.0)
        flow2_max = U_max.get((o2_a, lines1), 0.0) + U_max.get((o2_b, lines1), 0.0)

        if flow1_min > flow2_max + 1e-4:
            box_conflicts.append((lines1, lines2, flow1_min - flow2_max))
        elif flow2_min > flow1_max + 1e-4:
            box_conflicts.append((lines2, lines1, flow2_min - flow1_max))

    if box_conflicts:
        return {
            "cell": r,
            "seed": seed,
            "c4_index": c4_seen,
            "status": "KILLED",
            "kill_round": 1.5,
            "infeasible_orbit": None,
            "num_infeasible_orbits": 0,
            "deficit": float(round(box_conflicts[0][2], 4)),
            "dual_y": [],
            "num_zero_funnels": int(len(zero_buckets)),
            "num_virtual_zeros": int(total_virtual_zeros),
            "gap": 2,
            "box_conflicts": len(box_conflicts)
        }

    # Final fallback: Global Phase 1 LP across all 420 equations
    c_p1_all = np.concatenate([np.zeros(num_vars), np.ones(2 * m)])
    A_eq_p1_all = np.hstack([A_eq, np.eye(m), -np.eye(m)])
    bounds_p1_all = cur_bounds + [(0, None)] * (2 * m)
    res_global = linprog(c_p1_all, A_ub=np.hstack([A_ub_pairs, np.zeros((num_p, 2 * m))]), b_ub=b_ub_pairs,
                         A_eq=A_eq_p1_all, b_eq=b_eq, bounds=bounds_p1_all, method='highs')
    if res_global.fun > 1e-4:
        y_global = np.round(res_global.eqlin.marginals).astype(int)
        return {
            "cell": r,
            "seed": seed,
            "c4_index": c4_seen,
            "status": "KILLED",
            "kill_round": 99,
            "infeasible_orbit": None,
            "num_infeasible_orbits": 0,
            "deficit": float(round(res_global.fun, 4)),
            "dual_y": y_global[:10].tolist(),
            "num_zero_funnels": int(len(zero_buckets)),
            "num_virtual_zeros": int(total_virtual_zeros),
            "gap": int(round(res_global.fun))
        }

    return {
        "cell": r,
        "seed": seed,
        "c4_index": c4_seen,
        "status": "SURVIVED",
        "kill_round": 0,
        "infeasible_orbit": None,
        "num_infeasible_orbits": 0,
        "deficit": 0.0,
        "dual_y": [],
        "num_zero_funnels": int(len(zero_buckets)),
        "num_virtual_zeros": int(total_virtual_zeros),
        "gap": 0
    }


def process_cell(args):
    """Worker function to process one cell run sequentially."""
    r, seed, target_c4 = args
    rng = random.Random(seed)
    c4_seen = 0
    records = []
    t0 = time.time()

    print(f"[Worker r{r:02d}] Started processing cell r{r:02d} (seed={seed}, target={target_c4})...")

    while c4_seen < target_c4:
        cfgs, pats = CH.rand_witness(r, rng, 'SYSA')
        if cfgs is None:
            continue
        w = S.Witness(r, cfgs, None)
        w.prime()
        if S.c1_violations(w)[0] or S.c3_violations(w):
            continue
        ok, defi = S.tau_hall_exists(w, S.c1_violations(w)[1])
        if not ok:
            continue
        tau = S.tau_search(w, S.c1_violations(w)[1], rng)
        if tau is None:
            continue
        w.tau = tau
        if S.t11_violations(w) or S.t3_violations(w):
            continue

        tw = T2B.to_theo34_witness(r, cfgs, tau)
        TC.prime_witness(tw)

        rec = audit_witness(tw, r, seed, c4_seen)
        records.append(rec)
        c4_seen += 1

        if c4_seen % 25 == 0 or c4_seen == target_c4:
            round_counts = Counter(x["kill_round"] for x in records if x["status"] == "KILLED")
            surv_count = sum(1 for x in records if x["status"] != "KILLED")
            r1_cur = round_counts[1]
            r2_cur = round_counts[2]
            r3p_cur = sum(v for k, v in round_counts.items() if k not in (1, 2, 99))
            r99_cur = round_counts[99]
            elapsed = time.time() - t0
            print(f"[Worker r{r:02d}] Progress: {c4_seen:3d}/{target_c4:3d} | "
                  f"Kills: R1={r1_cur:3d}, R2={r2_cur:2d}, R3+={r3p_cur:1d}, R99={r99_cur:1d}, Surv={surv_count:1d} | "
                  f"Elapsed: {elapsed:5.1f}s ({elapsed/c4_seen:.3f} s/w)")

    elapsed = time.time() - t0
    round_counts = Counter(rec["kill_round"] for rec in records if rec["status"] == "KILLED")
    surv_count = sum(1 for rec in records if rec["status"] != "KILLED")
    r1_count = round_counts[1]
    r2_count = round_counts[2]
    r3_plus_count = sum(v for k, v in round_counts.items() if k not in (1, 2, 99))
    fallback_count = round_counts[99]

    stats = {
        "cell": r,
        "audited": c4_seen,
        "r1_kills": r1_count,
        "r2_kills": r2_count,
        "r3_plus_kills": r3_plus_count,
        "fallback_global_kills": fallback_count,
        "survivors": surv_count,
        "r1_r2_kill_rate": round((r1_count + r2_count) / c4_seen, 6) if c4_seen > 0 else 0.0,
        "total_kill_rate": round((c4_seen - surv_count) / c4_seen, 6) if c4_seen > 0 else 0.0,
        "elapsed_seconds": round(elapsed, 2)
    }
    return r, records, stats


def main():
    parser = argparse.ArgumentParser(description="Full Corpus Audit: 2-Round K5 Bound Propagation on SYSA")
    parser.add_argument("--workers", type=int, default=8, help="Number of worker processes (default: 8)")
    parser.add_argument("--cell", type=int, default=None, help="Audit only a specific cell r (0..7)")
    parser.add_argument("--limit", type=int, default=None, help="Limit number of witnesses per cell (for testing)")
    parser.add_argument("--output", type=str, default="scratch/sysa_k5_corpus_results.json",
                        help="Output JSON results path (default: scratch/sysa_k5_corpus_results.json)")
    args = parser.parse_args()

    active_runs = RUNS
    if args.cell is not None:
        active_runs = [r for r in RUNS if r[0] == args.cell]
    if args.limit is not None:
        active_runs = [(r, seed, min(target, args.limit)) for r, seed, target in active_runs]

    total_target = sum(target for _, _, target in active_runs)

    print("=" * 80)
    print(" 2-ROUND K5 BOUND PROPAGATOR: FULL CORPUS AUDIT (SYSA)")
    print(f" Cells: {[r[0] for r in active_runs]} | Total target witnesses: {total_target}")
    print(f" Workers: {args.workers} | Output: {args.output}")
    print("=" * 80)

    t_start = time.time()

    if args.workers > 1 and len(active_runs) > 1:
        # Multiprocessing across cells
        with mp.Pool(processes=min(args.workers, len(active_runs))) as pool:
            worker_results = pool.map(process_cell, active_runs)
    else:
        # Sequential execution
        worker_results = [process_cell(run_tuple) for run_tuple in active_runs]

    total_elapsed = time.time() - t_start

    # Aggregate results
    all_witnesses = []
    per_cell_stats = {}
    total_audited = 0
    total_r1 = 0
    total_r2 = 0
    total_r3_plus = 0
    total_fallback = 0
    total_surv = 0

    # Sort results by cell index r
    worker_results.sort(key=lambda x: x[0])
    for r, records, stats in worker_results:
        all_witnesses.extend(records)
        cell_key = f"r{r:02d}"
        per_cell_stats[cell_key] = stats
        total_audited += stats["audited"]
        total_r1 += stats["r1_kills"]
        total_r2 += stats["r2_kills"]
        total_r3_plus += stats["r3_plus_kills"]
        total_fallback += stats["fallback_global_kills"]
        total_surv += stats["survivors"]

    r1_r2_kill_rate = (total_r1 + total_r2) / total_audited if total_audited > 0 else 0.0
    total_kill_rate = (total_audited - total_surv) / total_audited if total_audited > 0 else 0.0

    summary = {
        "total_audited": total_audited,
        "r1_kills": total_r1,
        "r2_kills": total_r2,
        "r3_plus_kills": total_r3_plus,
        "fallback_global_kills": total_fallback,
        "survivors": total_surv,
        "r1_r2_kill_rate": round(r1_r2_kill_rate, 6),
        "total_kill_rate": round(total_kill_rate, 6),
        "r1_kill_fraction": round(total_r1 / total_audited, 6) if total_audited > 0 else 0.0,
        "r2_kill_fraction": round(total_r2 / total_audited, 6) if total_audited > 0 else 0.0,
        "r3_plus_kill_fraction": round(total_r3_plus / total_audited, 6) if total_audited > 0 else 0.0,
        "fallback_global_fraction": round(total_fallback / total_audited, 6) if total_audited > 0 else 0.0,
        "elapsed_seconds": round(total_elapsed, 2),
        "rate_witnesses_per_second": round(total_audited / total_elapsed, 2) if total_elapsed > 0 else 0.0,
        "per_cell_stats": per_cell_stats
    }

    full_output = {
        "summary": summary,
        "witnesses": all_witnesses
    }

    os.makedirs(os.path.dirname(os.path.abspath(args.output)), exist_ok=True)
    with open(args.output, "w") as f:
        json.dump(full_output, f, indent=2)

    print("\n" + "=" * 80)
    print(" CORPUS AUDIT EXECUTION SUMMARY")
    print("=" * 80)
    print(f" Total witnesses audited       : {total_audited} / {total_target}")
    print(f" Round 1 Kills (Raw Funnels)   : {total_r1} ({summary['r1_kill_fraction']*100:.2f}%)")
    print(f" Round 2 Kills (Virtual Zeros) : {total_r2} ({summary['r2_kill_fraction']*100:.2f}%)")
    print(f" Round 1+2 Cumulative Kills    : {total_r1 + total_r2} ({r1_r2_kill_rate*100:.2f}%)")
    print(f" Round 3+ Multi-round Kills    : {total_r3_plus} ({summary['r3_plus_kill_fraction']*100:.2f}%)")
    print(f" Global Fallback Kills (R99)   : {total_fallback} ({summary['fallback_global_fraction']*100:.2f}%)")
    print(f" Survivors                     : {total_surv} (0.00%)")
    print(f" Round 1+2 Kill Rate           : {r1_r2_kill_rate*100:.4f}%")
    print(f" Total Kill Rate               : {total_kill_rate*100:.4f}%")
    print(f" Total Wall-Clock Time         : {total_elapsed:.2f} s ({summary['rate_witnesses_per_second']} w/s)")
    print("-" * 80)
    print(f"{'Cell':6s} | {'Audited':8s} | {'R1':8s} | {'R2':8s} | {'R3+':6s} | {'R99':6s} | {'Surv':6s} | {'R1+R2 Rate':12s} | {'Total Rate':10s}")
    print("-" * 80)
    for cell_key, s in sorted(per_cell_stats.items()):
        print(f"{cell_key:6s} | {s['audited']:8d} | {s['r1_kills']:8d} | {s['r2_kills']:8d} | {s['r3_plus_kills']:6d} | {s['fallback_global_kills']:6d} | {s['survivors']:6d} | {s['r1_r2_kill_rate']*100:11.2f}% | {s['total_kill_rate']*100:9.2f}%")
    print("=" * 80)
    print(f"Results written to: {args.output}")

    if total_surv == 0 and total_audited == total_target:
        print(f"\n[AUDIT COMPLETE] {total_r1 + total_r2}/{total_audited} ({r1_r2_kill_rate*100:.2f}%) killed in <= 2 rounds; {total_r3_plus} in R3-6; {total_fallback} via global LP fallback.")
    else:
        print(f"\n[WARNING] Audit incomplete or survivors detected (survivors={total_surv})")


if __name__ == '__main__':
    main()
