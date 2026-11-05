"""Coupled 2-Anchor System for K = {01} (r01, P_2) at kind-2 grid edge-pair {e_0, e_1}.

Status: COMPILED (deterministic algorithms) / EXPLORED (heuristic searches across stars).
Adheres strictly to AGENTS.md four-state taxonomy.

Features:
1. Couples the 4 grid cells meeting both e0 and e1 across anchors via CROSS
   (80 linear equations on the 20 orbits avoiding both e0, e1).
2. Couples the 20 vertices meeting e0 (avoiding e1) and 20 vertices meeting e1
   (avoiding e0) with S1 saturation (n_letter = 0 at opposing anchor) and
   cross symmetry (z in Phi_0({2, y}) <=> y in Phi_2({0, z})).
3. Exact GF(2) elimination (arbitrary-precision integer bitwise Gaussian elimination).
4. Continuous LP relaxation (HiGHS) and 0-1 integer feasibility (MILP).
5. Double-evaluation testing on control graphs (Gamma3, Gamma4, BvLS) verifying
   agreement between option model (phi) and direct matrix adjacency (X).

Usage:
  python3 -I coupled_two_anchor.py --closed-stars [NCASES] [SEED] [STEPS] [TLIM]
  python3 -I coupled_two_anchor.py --control [CTL_PATH]
  python3 -I coupled_two_anchor.py --negative-control [SEED]
"""
import argparse
from collections import Counter
import itertools
import os
import pickle
import random
import sys
import time

import numpy as np

# Resolve paths to project modules
HERE = os.path.dirname(os.path.abspath(__file__))
WORKTREE = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(WORKTREE, "scripts", "z2_even_block"))
sys.path.insert(0, os.path.join(WORKTREE, "scripts", "z2_q0_global"))

import optsys as osy  # noqa: E402
import global_anchor as ga  # noqa: E402
import star_close as sc  # noqa: E402

TW = lambda z: z ^ 1


def add_cross_symmetry_coupling(rows, an0, base0, an1, base1, m=7):
    r"""Couples the 20 vertices meeting e0 (avoiding e1) and 20 vertices meeting e1 (avoiding e0).
    
    In Anchor 0 (e0=0, u0=0):
      V_{1 \ 0} are orbits meeting e1={2, 3}. Representative v = (2, y) with y in {4, ..., 2m-1}.
      For option j in opts(v), (A0, B0) = (Phi_0(v), Phi_0(tv)).
      
    In Anchor 1 (e1=1, u1=2):
      V_{0 \ 1} are orbits meeting e0={0, 1}. Representative w = (0, z) with z in {4, ..., 2m-1}.
      For option k in opts(w), (A1, B1) = (Phi_2(w), Phi_2(tw)).
      
    Symmetry:
      v ~ w   <=> z in Phi_0(v)  <=> y in Phi_2(w)   (Equation A)
      v ~ tw  <=> z in Phi_0(tv) <=> y in Phi_2(tw)  (Equation B)
      
    Adds 2 * (2m - 4)^2 linear equality equations (= 200 rows at m=7).
    """
    u0 = 2 * an0.e
    u1 = 2 * an1.e
    
    idx0_v = {}
    for j, o in enumerate(an0.opts):
        idx0_v.setdefault(o[1], []).append(j)

    idx1_w = {}
    for j, o in enumerate(an1.opts):
        idx1_w.setdefault(o[1], []).append(j)

    pts = [p for p in range(2 * m) if p // 2 not in (an0.e, an1.e)]
    n_rows = 0
    
    for y in pts:
        vmask = (1 << u1) | (1 << y)
        js0 = idx0_v.get(vmask, [])
        for z in pts:
            wmask = (1 << u0) | (1 << z)
            js1 = idx1_w.get(wmask, [])
            
            # Equation A: [z in A0] == [y in A1]  (adjacency v ~ w)
            rA = rows.add("cross_symm_A", 0, note=f"symm_A y={y} z={z}")
            for j in js0:
                if (an0.opts[j][3] >> z) & 1:
                    rows.acc(rA, base0 + j, 1)
            for k in js1:
                if (an1.opts[k][3] >> y) & 1:
                    rows.acc(rA, base1 + k, -1)
            n_rows += 1
            
            # Equation B: [z in B0] == [y in B1]  (adjacency v ~ tw <=> tv ~ w)
            rB = rows.add("cross_symm_B", 0, note=f"symm_B y={y} z={z}")
            for j in js0:
                if (an0.opts[j][4] >> z) & 1:
                    rows.acc(rB, base0 + j, 1)
            for k in js1:
                if (an1.opts[k][4] >> y) & 1:
                    rows.acc(rB, base1 + k, -1)
            n_rows += 1
            
    return n_rows


def build_coupled_system(stars, e0=0, e1=1, exact_g3=True, m=7, k=14, use_pins=True):
    """Build the fully coupled 2-anchor linear system for K = {e0, e1}."""
    u0 = 2 * e0
    u1 = 2 * e1
    
    # Anchor 0: e0, sat=[e1]
    an0 = osy.Anchor(m, e0, stars[u0][0], stars[u0][1], [e1], exact_g3, stars=stars if use_pins else None)
    # Anchor 1: e1, sat=[e0]
    an1 = osy.Anchor(m, e1, stars[u1][0], stars[u1][1], [e0], exact_g3, stars=stars if use_pins else None)
    
    if an0.empty or an1.empty:
        return None, None, f"Empty orbits: an{e0}={an0.empty}, an{e1}={an1.empty}"
        
    rows = osy.Rows()
    b0 = rows.add_vars(len(an0.opts))
    osy.fill_anchor(rows, an0, b0, f"a{e0}", k)
    b1 = rows.add_vars(len(an1.opts))
    osy.fill_anchor(rows, an1, b1, f"a{e1}", k)
    
    # 1. CROSS grid-cell coupling across orbits avoiding both e0 and e1
    n_cross_grid = osy.add_links(rows, an0, b0, an1, b1)
    
    # 2. Cross symmetry coupling between vertices meeting e0 and vertices meeting e1
    n_cross_symm = add_cross_symmetry_coupling(rows, an0, b0, an1, b1, m=m)
    
    return rows, (an0, b0, an1, b1), {
        "opts0": len(an0.opts),
        "opts1": len(an1.opts),
        "total_vars": rows.nvar,
        "total_rows": len(rows.fam),
        "cross_grid_rows": n_cross_grid,
        "cross_symm_rows": n_cross_symm,
    }


def solve_lp(rows, tlim=60.0):
    """Solve LP relaxation via HiGHS and compute fractionality."""
    from scipy.optimize import linprog
    A, b = osy.to_csr(rows)
    t0 = time.time()
    res = linprog(
        np.zeros(rows.nvar),
        A_eq=A,
        b_eq=b,
        bounds=(0, 1),
        method="highs",
        options={"time_limit": tlim, "presolve": True},
    )
    dt = time.time() - t0
    frac = 0
    if res.status == 0 and res.x is not None:
        frac = int(np.sum((res.x > 1e-6) & (res.x < 1 - 1e-6)))
    return res.status, dt, frac, res


def solve_milp(rows, tlim=60.0, disp=False):
    """Solve 0-1 integer feasibility via HiGHS MILP."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    A, b = osy.to_csr(rows)
    t0 = time.time()
    res = milp(
        np.zeros(rows.nvar),
        constraints=[LinearConstraint(A, b, b)],
        integrality=np.ones(rows.nvar),
        bounds=Bounds(0, 1),
        options={"time_limit": tlim, "presolve": True, "disp": disp},
    )
    dt = time.time() - t0
    return res.status, dt, res


def run_closed_stars(ncases=5, seed=9, steps=500, tlim=60.0, milp_tlim=30.0):
    """Evaluate coupled 2-anchor system across closed stars for K = {01} (r01, P_2)."""
    print(f"=== Coupled 2-Anchor System: Closed Stars Evaluation (K={{01}}, cases={ncases}, seed={seed}) ===")
    K = {(0, 1)}
    rng = random.Random(seed)
    tally = Counter()
    results = []

    for case in range(ncases):
        print(f"\n--- Case {case} ---")
        a, stars = ga.draw_stars(K, rng)
        s0, v0 = sc.score(sc.even_stars(stars))
        s, stars, v, it, dt_close = sc.close(stars, rng, steps)
        print(f"Star closure: violations {s0} -> {s} after {it} steps ({dt_close:.2f}s)")
        if s > 0:
            print("  Star could not be closed; skipping.")
            tally["star_not_closed"] += 1
            continue
            
        tally["star_closed"] += 1
        
        # Build coupled system
        t0_b = time.time()
        rows, data, info = build_coupled_system(stars, e0=0, e1=1, exact_g3=True, m=7, k=14, use_pins=True)
        dt_b = time.time() - t0_b
        
        if rows is None:
            print(f"  System build failed: {info}")
            tally["empty_orbit"] += 1
            continue
            
        print(f"System built in {dt_b:.2f}s: vars {info['total_vars']}, rows {info['total_rows']} "
              f"(an0: {info['opts0']}, an1: {info['opts1']}, cross_grid: {info['cross_grid_rows']}, cross_symm: {info['cross_symm_rows']})")

        # 1. GF(2) Elimination
        t0_gf2 = time.time()
        v_gf2, rank_gf2, cert_gf2 = osy.gf2_eliminate(rows)
        dt_gf2 = time.time() - t0_gf2
        print(f"GF(2) Elimination ({dt_gf2:.2f}s): {v_gf2}, rank: {rank_gf2} / {rows.nvar}")
        tally[f"gf2_{v_gf2}"] += 1

        # 2. Continuous LP Relaxation
        st_lp, dt_lp, frac, res_lp = solve_lp(rows, tlim=tlim)
        lp_msg = "Optimal/Feasible" if st_lp == 0 else f"Status {st_lp} ({res_lp.message})"
        print(f"LP Relaxation ({dt_lp:.2f}s): {lp_msg}, fractional variables: {frac} / {rows.nvar}")
        tally[f"lp_status_{st_lp}"] += 1

        # 3. 0-1 Integer Feasibility (MILP)
        st_milp, dt_milp, res_milp = solve_milp(rows, tlim=milp_tlim)
        milp_msg = "Feasible" if st_milp == 0 else f"Status {st_milp} ({res_milp.message})"
        print(f"MILP Feasibility ({dt_milp:.2f}s): {milp_msg}")
        tally[f"milp_status_{st_milp}"] += 1

        results.append({
            "case": case,
            "violations_initial": s0,
            "steps": it,
            "vars": info["total_vars"],
            "rows": info["total_rows"],
            "gf2_status": v_gf2,
            "gf2_rank": rank_gf2,
            "lp_status": st_lp,
            "lp_frac": frac,
            "milp_status": st_milp,
        })

    print(f"\nSummary Tally: {dict(tally)}")
    return results


def run_control_double_evaluation(ctl_path=None):
    """Double-evaluation on control graphs (Gamma3, Gamma4, BvLS): Option model (phi) vs Direct Matrix (X)."""
    print("=== Control Graphs Double-Evaluation: Option Model (Phi) vs Adjacency Matrix (X) ===")
    
    if ctl_path is None:
        candidates = [
            os.path.expanduser("~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"),
            os.path.join(WORKTREE, "scripts", "ctl_cache.pkl"),
        ]
        for cnd in candidates:
            if os.path.exists(cnd):
                ctl_path = cnd
                break
                
    if not ctl_path or not os.path.exists(ctl_path):
        raise FileNotFoundError(f"Control pickle not found at {ctl_path}")

    print(f"Loading control records from: {ctl_path}")
    with open(ctl_path, "rb") as f:
        data = pickle.load(f)

    target_graphs = ["Gamma3", "Gamma4", "BvLS"]
    results = {}

    for graph_name in target_graphs:
        c = next((rec for rec in data if rec["graph"] == graph_name and rec["K"]), None)
        if not c:
            print(f"Graph {graph_name} with K not found; skipping.")
            continue

        e0, e1 = c["K"][0]
        u0, u1 = 2 * e0, 2 * e1
        m = c["m"]
        k = 2 * m
        idx = c["idx"]
        phi = c["phi"]
        X = np.asarray(c["X"])

        print(f"\n--- {graph_name} (m={m}, k={k}, kind-2 pair: {{{e0}, {e1}}}) ---")

        # 1. Double-Evaluation: CROSS Grid Cells
        cross_agree = 0
        cross_disagree = 0
        far = [tuple(sorted(e)) for e in c["NE"] if min(e) % 2 == 0]

        for v in far:
            if e0 in (v[0] // 2, v[1] // 2) or e1 in (v[0] // 2, v[1] // 2):
                continue
            tv = tuple(sorted((v[0] ^ 1, v[1] ^ 1)))
            
            # 4 grid cells
            cells = [
                (u0, u1, 0, u1 in phi[u0][idx[v]], 0 in phi[u1][idx[v]]),
                (u0, TW(u1), 0, TW(u1) in phi[u0][idx[v]], 1 in phi[u1][idx[tv]]),
                (TW(u0), u1, 0, TW(u1) in phi[u0][idx[tv]], 1 in phi[u1][idx[v]]),
                (TW(u0), TW(u1), 0, u1 in phi[u0][idx[tv]], 0 in phi[u1][idx[tv]]),
            ]
            for p0, p1, _, opt0, opt1 in cells:
                cell_v = tuple(sorted((p0, p1)))
                x_val = int(X[idx[cell_v], idx[v]])
                if opt0 == opt1 == (x_val == 1):
                    cross_agree += 1
                else:
                    cross_disagree += 1

        print(f"CROSS Grid Cells: agreements = {cross_agree}, disagreements = {cross_disagree}")

        # 2. Double-Evaluation: Cross Symmetry on V_{0 \ 1} and V_{1 \ 0}
        symm_agree = 0
        symm_disagree = 0
        pts = [p for p in range(2 * m) if p // 2 not in (e0, e1)]

        for y in pts:
            v = tuple(sorted((u1, y)))
            tv = tuple(sorted((u1 ^ 1, y ^ 1)))
            for z in pts:
                w = tuple(sorted((u0, z)))
                tw = tuple(sorted((u0 ^ 1, z ^ 1)))

                # Method A: Option Model (phi)
                zA0 = int(z in phi[u0][idx[v]])
                yA1 = int(y in phi[u1][idx[w]])
                zB0 = int(z in phi[u0][idx[tv]])
                yB1 = int(y in phi[u1][idx[tw]])

                # Method B: Direct Adjacency Matrix (X)
                X_vw = int(X[idx[v], idx[w]])
                X_tvw = int(X[idx[tv], idx[w]])

                if (zA0 == yA1 == X_vw) and (zB0 == yB1 == X_tvw):
                    symm_agree += 2
                else:
                    symm_disagree += 2

        print(f"Cross Symmetry Coupling: agreements = {symm_agree}, disagreements = {symm_disagree}")

        # 3. Plug-In Evaluation on Restricted Option System
        stars = {p: (c["mu"][p], c["nu"][p]) for p in range(2 * m)}
        an0_full = osy.Anchor(m, e0, stars[u0][0], stars[u0][1], [e1], False, stars=stars)
        an1_full = osy.Anchor(m, e1, stars[u1][0], stars[u1][1], [e0], False, stars=stars)

        # Restrict options to true option + up to 20 random others
        rng = random.Random(42)
        true0, true1 = {}, {}
        for oi, (a, b_pt) in enumerate(an0_full.orbs):
            v = (a, b_pt)
            tv = tuple(sorted((a ^ 1, b_pt ^ 1)))
            true0[oi] = (sum(1 << z for z in phi[u0][idx[v]]), sum(1 << z for z in phi[u0][idx[tv]]))
        for oi, (a, b_pt) in enumerate(an1_full.orbs):
            v = (a, b_pt)
            tv = tuple(sorted((a ^ 1, b_pt ^ 1)))
            true1[oi] = (sum(1 << z for z in phi[u1][idx[v]]), sum(1 << z for z in phi[u1][idx[tv]]))

        chosen0, chosen1 = {}, {}
        for o in an0_full.opts:
            chosen0.setdefault(o[0], []).append((o[3], o[4]))
        for o in an1_full.opts:
            chosen1.setdefault(o[0], []).append((o[3], o[4]))

        keep_set0 = {}
        for oi, lst in chosen0.items():
            others = [ab for ab in lst if ab != true0[oi]]
            keep_set0[oi] = set([true0[oi]] + rng.sample(others, min(20, len(others))))
        keep_set1 = {}
        for oi, lst in chosen1.items():
            others = [ab for ab in lst if ab != true1[oi]]
            keep_set1[oi] = set([true1[oi]] + rng.sample(others, min(20, len(others))))

        an0_restr = osy.Anchor(m, e0, stars[u0][0], stars[u0][1], [e1], False, stars=stars,
                               keep=lambda oi, A, B: (A, B) in keep_set0[oi])
        an1_restr = osy.Anchor(m, e1, stars[u1][0], stars[u1][1], [e0], False, stars=stars,
                               keep=lambda oi, A, B: (A, B) in keep_set1[oi])

        rows = osy.Rows()
        b0 = rows.add_vars(len(an0_restr.opts))
        osy.fill_anchor(rows, an0_restr, b0, f"a{e0}", k)
        b1 = rows.add_vars(len(an1_restr.opts))
        osy.fill_anchor(rows, an1_restr, b1, f"a{e1}", k)
        osy.add_links(rows, an0_restr, b0, an1_restr, b1)
        add_cross_symmetry_coupling(rows, an0_restr, b0, an1_restr, b1, m=m)

        # Form true point vector
        pos0 = {(o[0], o[3], o[4]): j for j, o in enumerate(an0_restr.opts)}
        pos1 = {(o[0], o[3], o[4]): j for j, o in enumerate(an1_restr.opts)}
        x_true = np.zeros(rows.nvar, dtype=np.int64)
        for oi, ab in true0.items():
            x_true[b0 + pos0[(oi, ab[0], ab[1])]] = 1
        for oi, ab in true1.items():
            x_true[b1 + pos1[(oi, ab[0], ab[1])]] = 1

        bad_rows = osy.check_point(rows, x_true)
        print(f"Plug-In Evaluation: total rows = {len(rows.fam)}, vars = {rows.nvar}, violated rows = {len(bad_rows)}")

        # GF(2) and LP on restricted system
        v_gf2, rank_gf2, _ = osy.gf2_eliminate(rows)
        st_lp, dt_lp, _, _ = solve_lp(rows, tlim=30.0)
        print(f"Restricted System Solvers: GF(2) = {v_gf2} (rank {rank_gf2}), LP Status = {st_lp} ({dt_lp:.2f}s)")

        results[graph_name] = {
            "cross_agreements": cross_agree,
            "cross_disagreements": cross_disagree,
            "symm_agreements": symm_agree,
            "symm_disagreements": symm_disagree,
            "plug_in_violated_rows": len(bad_rows),
            "gf2_status": v_gf2,
            "lp_status": st_lp,
        }

    return results


def rand_fpf(points, rng):
    """Draw a random fixed-point-free involution on points."""
    pts = points[:]
    rng.shuffle(pts)
    inv = {}
    for i in range(0, len(pts), 2):
        inv[pts[i]] = pts[i + 1]
        inv[pts[i + 1]] = pts[i]
    return inv


def run_negative_control(seed=42):
    """Negative control: NSAT = 3 (K = {01, 02, 03}), verifying inconsistency by Theorem P'."""
    print("=== Negative Control: NSAT = 3 (Theorem P' Refutation) ===")
    rng = random.Random(seed)
    
    # Anchor 0 with K = {01, 02, 03}
    mu = rand_fpf(list(range(8, 14)), rng)
    nu = rand_fpf(list(range(8, 14)), rng)
    for s in (1, 2, 3):
        mu[2 * s], mu[2 * s + 1] = 2 * s + 1, 2 * s
        nu[2 * s], nu[2 * s + 1] = 2 * s + 1, 2 * s
        
    an0 = osy.Anchor(7, 0, mu, nu, (1, 2, 3), exact_g3=True)
    rows = osy.Rows()
    b0 = rows.add_vars(len(an0.opts))
    osy.fill_anchor(rows, an0, b0, "a0", 14)
    
    verdict, rank, cert = osy.gf2_eliminate(rows)
    print(f"NSAT = 3 Result: GF(2) = {verdict}, rank = {rank}")
    if cert:
        summary = osy.cert_summary(rows, cert)
        print(f"Certificate rows = {summary['rows']}, odd_coefficients = {summary['odd_coefficients']}, rhs = {summary['rhs']}")
        print(f"Families: {summary['families']}")
        
    return verdict, rank, cert


def main():
    parser = argparse.ArgumentParser(description="Coupled 2-Anchor System for Conway 99-Graph (K={01})")
    parser.add_argument("--closed-stars", action="store_true", help="Evaluate closed stars for K={01}")
    parser.add_argument("--control", action="store_true", help="Run double-evaluation on control graphs")
    parser.add_argument("--negative-control", action="store_true", help="Run negative control (NSAT=3)")
    parser.add_argument("--ncases", type=int, default=5, help="Number of closed star cases")
    parser.add_argument("--seed", type=int, default=9, help="Random seed")
    parser.add_argument("--steps", type=int, default=500, help="Local search steps for closure")
    parser.add_argument("--tlim", type=float, default=60.0, help="LP time limit (seconds)")
    parser.add_argument("--milp-tlim", type=float, default=30.0, help="MILP time limit (seconds)")
    parser.add_argument("--ctl-path", type=str, default=None, help="Path to q0_ctl.pkl")

    args = parser.parse_args()

    # If no flags passed, run closed stars by default
    if not (args.closed_stars or args.control or args.negative_control):
        args.closed_stars = True

    if args.control:
        run_control_double_evaluation(ctl_path=args.ctl_path)

    if args.negative_control:
        run_negative_control(seed=args.seed)

    if args.closed_stars:
        run_closed_stars(ncases=args.ncases, seed=args.seed, steps=args.steps, tlim=args.tlim, milp_tlim=args.milp_tlim)


if __name__ == "__main__":
    main()
