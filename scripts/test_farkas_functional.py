#!/usr/bin/env python3
import sys, random
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/finalw_p65")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/theo_p62")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/exhaust_p64")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/exhaust_p64/lib")
import fbasis as FB, s4_chain as CH, sound64 as S, exlib as X
import t_common as TC, t2b_cell as T2B, layer2 as L2

def evaluate_witness(w_name, r, seed, target_attempt):
    rng = random.Random(seed)
    found_att = 0
    for attempt in range(500):
        cfgs, pats = CH.rand_witness(r, rng, 'SYSA')
        if cfgs is None: continue
        w = S.Witness(r, cfgs, None)
        w.prime()
        if S.c1_violations(w)[0] or S.c3_violations(w): continue
        ok, defi = S.tau_hall_exists(w, S.c1_violations(w)[1])
        if not ok: continue
        tau = S.tau_search(w, S.c1_violations(w)[1], rng)
        if tau is None: continue
        w.tau = tau
        if S.t11_violations(w) or S.t3_violations(w): continue
        if attempt != target_attempt: continue

        print(f"\n=================== {w_name} (r={r}, seed={seed}, attempt={target_attempt}) ===================")
        tw = T2B.to_theo34_witness(r, cfgs, tau)
        TC.prime_witness(tw)
        rows = TC.measure_witness(tw)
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

        A_ub = np.zeros((num_p, num_vars))
        b_ub = np.ones(num_p)
        for i in range(num_p):
            A_ub[i, i] = 1.0
            A_ub[i, num_p + i] = 1.0

        # Phase 1 LP
        c_p1 = np.concatenate([np.zeros(num_vars), np.ones(2*m)])
        A_eq_p1 = np.hstack([A_eq, np.eye(m), -np.eye(m)])
        bounds_p1 = [(0, 1)]*num_vars + [(0, None)]*(2*m)
        res_p1 = linprog(c_p1, A_ub=np.hstack([A_ub, np.zeros((num_p, 2*m))]), b_ub=b_ub,
                         A_eq=A_eq_p1, b_eq=b_eq, bounds=bounds_p1, method='highs')
        print(f"Phase 1 min infeasibility sum: {res_p1.fun:.4f}")

        # Dual vector on equality constraints
        # In scipy linprog, res.eqlin.marginals is the dual vector y for A_eq
        y_opt = res_p1.eqlin.marginals

        # Group y_opt by d_r in {0, 1, 2}
        d_vals = b_eq.astype(int)
        for d in [0, 1, 2]:
            idx = np.where(d_vals == d)[0]
            if len(idx) > 0:
                y_sub = y_opt[idx]
                print(f"d={d} ({len(idx)} buckets): y* mean={np.mean(y_sub):.4f}, std={np.std(y_sub):.4f}, min={np.min(y_sub):.4f}, max={np.max(y_sub):.4f}")

        # Now test heuristic dual vectors
        for name, fn in [
            ("Heuristic A (y=-4 if d=0, 0 if d=1, +1 if d=2)", lambda d: -4 if d==0 else (0 if d==1 else 1)),
            ("Heuristic B (y=-4 if d=0, -1 if d=1, +1 if d=2)", lambda d: -4 if d==0 else (-1 if d==1 else 1)),
            ("Heuristic C (y=-2 if d=0, 0 if d=1, +1 if d=2)", lambda d: -2 if d==0 else (0 if d==1 else 1)),
            ("Heuristic D (y=-1 if d=0, 0 if d=1, +1 if d=2)", lambda d: -1 if d==0 else (0 if d==1 else 1)),
            ("Optimal HiGHS y*", lambda d, full_y=y_opt: full_y)
        ]:
            if callable(fn) and name.startswith("Heuristic"):
                y_h = np.array([fn(d) for d in d_vals])
            else:
                y_h = y_opt

            lhs = np.dot(y_h, b_eq)

            # RHS = sum_e max(0, (A_eq^T y)_{u_e}, (A_eq^T y)_{v_e})
            A_T_y = A_eq.T @ y_h
            rhs = 0.0
            for e in range(num_p):
                val_u = A_T_y[e]
                val_v = A_T_y[num_p + e]
                rhs += max(0.0, val_u, val_v)

            gap = lhs - rhs
            print(f"  {name}: LHS={lhs:.2f}, RHS={rhs:.2f}, GAP (LHS - RHS)={gap:.2f} -> {'KILLED!' if gap > 1e-4 else 'inconclusive'}")
        break

# Test r00 attempt 81
evaluate_witness("r00 attempt 81 (3% survivor)", 0, 7902, 81)

# Test attempt 309
evaluate_witness("Attempt 309 (minimal 8 defect)", 0, 12345, 309)
