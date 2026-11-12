#!/usr/bin/env python3
"""Export representative SYSA 1-round kill traces in the exact JSON schema
requested by the research consultant for Round 6.
Covers types r00, r01, r04, and r07 (4 witnesses each, 16 total).
"""
import json
import os
import random
import sys

sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/finalw_p65")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/exhaust_p64")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/exhaust_p64/lib")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/cross_p57")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/theo_p62")

import s4_chain as CH
import sound64 as S
import t_common as TC
import t2b_cell as T2B
import layer2b as L2B
import t2_class as CLO
import kernel_data as KD

SEEDS = {0: 7902, 1: 7921, 4: 7931, 7: 7941}
UNSET, ZERO, U, V = -1, 0, 1, 2


def extract_trace(r, wit_idx, cfgs, tau):
    tw = T2B.to_theo34_witness(r, cfgs, tau)
    TC.prime_witness(tw)
    rows = TC.measure_witness(tw)
    pairs, eqs, idx = L2B.build_system_b(tw)
    labels = CLO.eq_labels()

    state = {}
    history = []
    
    # Pass 1: Record zero-forcing
    zero_eqs = [ei for ei, (t, rhs) in enumerate(eqs) if rhs == 0]
    for ei in zero_eqs:
        terms, rhs = eqs[ei]
        o, k, side = labels[ei]
        sign_char = "+" if side == "a" else "-"
        for (vi, term_side) in terms:
            if state.get(vi, UNSET) == UNSET:
                state[vi] = ZERO
                p = pairs[vi]
                history.append(
                    f"eq {ei} (orbit {o} in P_{L2B.lines_of(o)}, anchor line {k}, sign {sign_char}) "
                    f"has rhs=0 -> forces Kneser variable {vi} {p} to 0"
                )

    # Now evaluate bounds on all equations
    killed_ei = None
    kill_mechanism = None
    for ei, (terms, rhs) in enumerate(eqs):
        lo = sum(1 for (vi, side) in terms if state.get(vi, UNSET) == (U if side == 0 else V))
        hi = sum(1 for (vi, side) in terms if state.get(vi, UNSET) in (UNSET, (U if side == 0 else V)))
        if lo > rhs:
            killed_ei = ei
            kill_mechanism = "row_capacity_overflow"
            break
        elif hi < rhs:
            killed_ei = ei
            kill_mechanism = "degree_underflow"
            break

    if killed_ei is None:
        return None

    terms, rhs = eqs[killed_ei]
    o_kill, k_kill, side_kill = labels[killed_ei]
    sign_kill = "+" if side_kill == "a" else "-"
    ij = list(L2B.lines_of(o_kill))

    history.append(
        f"terminal contradiction on eq {killed_ei} (orbit {o_kill} in P_{ij}, anchor line {k_kill}, sign {sign_kill}): "
        f"demands rhs={rhs}, but available upper bound hi={hi} < {rhs} (all {len(terms)} incident Kneser edges clamped to 0)"
    )

    # Identify primary conflicting partner orbit from the first forced term
    first_vi, _ = terms[0]
    pair0 = pairs[first_vi]
    o_conf = pair0[1] if pair0[0] == o_kill else pair0[0]
    kl = list(L2B.lines_of(o_conf))

    # Build row demands across the 5 non-anchor lines
    def orbit_demands(orbit):
        mo = rows[orbit]
        d_plus = []
        d_minus = []
        cur_ij = L2B.lines_of(orbit)
        other_lines = [l for l in range(7) if l not in cur_ij]
        for l in other_lines:
            sa, sb, tk = mo["per_fun"].get(str(l), (0, 0, False))
            # d_a = 2 - tk - sa, d_b = 2 - tk - sb
            tau_val = 1 if tk else 0
            d_plus.append(2 - tau_val - sa)
            d_minus.append(2 - tau_val - sb)
        return d_plus, d_minus

    dp_kill, dm_kill = orbit_demands(o_kill)
    dp_conf, dm_conf = orbit_demands(o_conf)

    trace = {
        "skeleton_id": f"sysa_r{r:02d}_wit_{wit_idx:02d}",
        "k_type": f"r{r:02d}",
        "kill_mechanism": kill_mechanism,
        "offending_box": {
            "P_ij": ij,
            "P_kl": kl,
            "sign": sign_kill,
        },
        "conflicting_rows": [
            {
                "orbit_id": f"O_{o_kill}",
                "line_pair": ij,
                "demands_d_plus": dp_kill,
                "demands_d_minus": dm_kill,
                "tau_partner": f"O_{tw['tau'][o_kill]}",
                "tightened_bounds": {
                    f"{kl[0]}{kl[1]}": {"min": 0, "max": 0}
                },
            },
            {
                "orbit_id": f"O_{o_conf}",
                "line_pair": kl,
                "demands_d_plus": dp_conf,
                "demands_d_minus": dm_conf,
                "tau_partner": f"O_{tw['tau'][o_conf]}",
                "tightened_bounds": {
                    f"{ij[0]}{ij[1]}": {"min": 0, "max": 0}
                },
            },
        ],
        "propagation_chain": history[:15] + [history[-1]],
    }
    return trace


def main():
    traces = []
    for r in [0, 1, 4, 7]:
        rng = random.Random(SEEDS[r])
        collected = 0
        for attempt in range(500):
            cfgs, pats = CH.rand_witness(r, rng, "SYSA")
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

            tr = extract_trace(r, collected, cfgs, tau)
            if tr is not None:
                traces.append(tr)
                collected += 1
                if collected >= 4:
                    break
        print(f"Type r{r:02d}: collected {collected} traces.")

    out_path = "/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/scratch/p52_expert/sysa_kill_traces_16.json"
    with open(out_path, "w") as f:
        json.dump(traces, f, indent=2)
    print(f"Wrote {len(traces)} traces to {out_path}")


if __name__ == "__main__":
    main()
