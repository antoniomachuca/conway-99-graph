#!/usr/bin/env python3
"""Orientation-stratified closed-star census (mixed blocks, sources/sinks).

Usage:
  strat_orient.py census KSPEC NCASES SEED STEPS MODE [ANCHORS]
  strat_orient.py force ROLE KAPPA NCASES SEED STEPS MODE [ANCHORS]

MODE in {none, gf2, lp}; ANCHORS like 0 or 0,1,2 or all.
"""
import itertools
import os
import random
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(SCRIPTS, "z2_block_patterns"))
sys.path.insert(0, os.path.join(SCRIPTS, "z2_kempty_vertex"))
sys.path.insert(0, os.path.join(SCRIPTS, "z2_q0_global"))

import block_search as bs  # noqa: E402
import bp_close as bpc  # noqa: E402
import global_anchor as ga  # noqa: E402
import star_close as sc  # noqa: E402


def build_force_skeleton(role, kappa, rng, p1):
    a = [[0] * 7 for _ in range(7)]
    for j in range(1, kappa + 1):
        a[0][j] = a[j][0] = 1
    for j in range(kappa + 1, 7):
        if role == "source":
            a[0][j] = 1
            a[j][0] = 0
        elif role == "sink":
            a[0][j] = 0
            a[j][0] = 1
        else:
            raise ValueError(f"Unknown role {role}")
    for i in range(1, 7):
        for j in range(i + 1, 7):
            while True:
                x, y = int(rng.random() < p1), int(rng.random() < p1)
                if not (x and y):
                    break
            a[i][j], a[j][i] = x, y
    return a


def draw_stars_from_skeleton(a, rng):
    stars = {}
    for e in range(7):
        mu, nu = {}, {}
        for j in range(7):
            if j == e:
                continue
            if a[e][j]:
                mu[2 * j], mu[2 * j + 1] = 2 * j + 1, 2 * j
            if a[j][e]:
                nu[2 * j], nu[2 * j + 1] = 2 * j + 1, 2 * j
        rem_mu = [z for z in range(14) if z // 2 != e and z not in mu]
        rem_nu = [z for z in range(14) if z // 2 != e and z not in nu]
        m1 = ga.matching_no_twin(rem_mu, rng)
        n1 = ga.matching_no_twin(rem_nu, rng)
        if m1 is None or n1 is None:
            return None
        mu.update(m1)
        nu.update(n1)
        stars[2 * e] = (mu, nu)
    for e in range(7):
        mu, nu = stars[2 * e]
        stars[2 * e + 1] = ({x: ga.TW(mu[ga.TW(x)]) for x in mu}, {x: ga.TW(nu[ga.TW(x)]) for x in nu})
    for p in range(14):
        for u in range(14):
            if p // 2 == u // 2:
                continue
            assert (stars[p][1][u] == ga.TW(u)) == (stars[u][0][p] == ga.TW(p)), (p, u)
    return stars


def draw_force_stars(role, kappa, rng, p1):
    while True:
        a = build_force_skeleton(role, kappa, rng, p1)
        stars = draw_stars_from_skeleton(a, rng)
        if stars is not None:
            return a, stars


def is_allowed(kappa_e, block_sizes):
    if kappa_e > 2:
        return False
    for r in range(1, len(block_sizes) + 1):
        for sub in itertools.combinations(block_sizes, r):
            if sum(sub) == 3:
                return False
    return True


def run(cmd_type, args):
    if cmd_type == "census":
        kspec = args[0]
        ncases = int(args[1])
        seed = int(args[2])
        steps = int(args[3])
        mode = args[4]
        anchors_arg = args[5] if len(args) > 5 else "0"
        K = ga.parse_k(kspec)
    elif cmd_type == "force":
        role = args[0]
        kappa = int(args[1])
        ncases = int(args[2])
        seed = int(args[3])
        steps = int(args[4])
        mode = args[5]
        anchors_arg = args[6] if len(args) > 6 else "0"
        if role not in ("source", "sink"):
            raise ValueError(f"Invalid role: {role}")
        if kappa not in (0, 1, 2):
            raise ValueError(f"Invalid kappa: {kappa}")
    else:
        raise ValueError(f"Unknown command: {cmd_type}")

    if anchors_arg == "all":
        anchors_list = list(range(7))
    else:
        anchors_list = [int(x) for x in anchors_arg.split(",")]

    p1 = float(os.environ.get("P1", 1 / 7))
    all7_env = os.environ.get("ALL7") == "1"
    rng = random.Random(seed)

    # Counters for SUMMARY
    tally_anchors = Counter()
    tally_mixed_blocks = Counter()
    tally_zbases_both_mixed = Counter()
    tally_zbases_all = Counter()
    tally_verdicts = Counter()
    tally_rejected_patterns = Counter()

    draws_total = 0
    draws_closed = 0
    draws_admissible = 0

    orig_score = sc.score
    sc.score = bpc.make_score(orig_score)

    try:
        for case in range(ncases):
            draws_total += 1
            if cmd_type == "census":
                a, stars = ga.draw_stars(K, rng, p1=p1)
            else:
                a, stars = draw_force_stars(role, kappa, rng, p1=p1)

            s, closed_stars, v, it, dt = sc.close(stars, rng, steps)
            if s != 0:
                continue
            draws_closed += 1

            # Assert skeleton / label preservation
            for e in range(7):
                for j in range(7):
                    if j == e:
                        continue
                    out_b = (closed_stars[2 * e][0][2 * j] == 2 * j + 1)
                    inn_b = (closed_stars[2 * e][1][2 * j] == 2 * j + 1)
                    assert out_b == bool(a[e][j]), (
                        f"Closure modified out(e={e}, j={j}): star={out_b}, skeleton={a[e][j]}"
                    )
                    assert inn_b == bool(a[j][e]), (
                        f"Closure modified inn(e={e}, j={j}): star={inn_b}, skeleton={a[j][e]}"
                    )

            # Check bp_score_of == 0 and print it
            bp_val, bp_ex = bpc.bp_score_of(sc.even_stars(closed_stars))
            assert bp_val == 0, f"bp_score non-zero: {bp_val}, {bp_ex}"
            print(f"bp_score {bp_val}", flush=True)

            # Check allowed(e) for all 7 e
            anchor_data = {}
            first_offending_pat = None
            is_admissible = True

            for e in range(7):
                blks = bs.blocks(closed_stars, e)
                sizes = [len(b) for b in blks]
                pat_e = tuple(sorted(sizes, reverse=True))

                out_edges = {j for j in range(7) if j != e and closed_stars[2 * e][0][2 * j] == 2 * j + 1}
                inn_edges = {j for j in range(7) if j != e and closed_stars[2 * e][1][2 * j] == 2 * j + 1}
                k_edges = out_edges & inn_edges
                a_edges = out_edges - inn_edges
                b_edges = inn_edges - out_edges
                z_edges = {j for j in range(7) if j != e} - (out_edges | inn_edges)

                kap_e = len(k_edges)
                z_e = len(z_edges)
                O_e = len(out_edges)
                I_e = len(inn_edges)

                if not is_allowed(kap_e, sizes):
                    if first_offending_pat is None:
                        first_offending_pat = pat_e
                    is_admissible = False

                # Extract block info (size, a, b, z) for blocks of size >= 2
                blocks_info = []
                mixed_count = 0
                block_of_j = {}
                for b in sorted(blks, key=lambda b: (-len(b), b)):
                    b_set = set(b)
                    for j in b:
                        block_of_j[j] = b
                    if len(b) >= 2:
                        ac = len(b_set & a_edges)
                        bc = len(b_set & b_edges)
                        zc = len(b_set & z_edges)
                        blocks_info.append((len(b), ac, bc, zc))
                        if zc >= 1 and (ac + bc) >= 1:
                            mixed_count += 1

                anchor_data[e] = {
                    "pat": pat_e,
                    "kap": kap_e,
                    "z": z_e,
                    "O": O_e,
                    "I": I_e,
                    "blocks_info": blocks_info,
                    "mixed_count": mixed_count,
                    "blks": blks,
                    "block_of_j": block_of_j,
                    "a_edges": a_edges,
                    "b_edges": b_edges,
                    "z_edges": z_edges,
                    "k_edges": k_edges,
                }

            if not is_admissible:
                tally_rejected_patterns[first_offending_pat] += 1
                continue

            draws_admissible += 1

            # Print anchor lines A
            for e in range(7):
                d = anchor_data[e]
                blocks_str = str(d["blocks_info"])
                print(
                    f"A e={e} pat={d['pat']} kap={d['kap']} z={d['z']} O={d['O']} I={d['I']} "
                    f"blocks={blocks_str} mixed={d['mixed_count']}",
                    flush=True,
                )
                # Tally anchor summary: (pattern, kappa, z, O mod 2, mixed>0)
                tally_anchors[(d["pat"], d["kap"], d["z"], d["O"] % 2, d["mixed_count"] > 0)] += 1

                # Tally mixed blocks: (size, z, a mod 2)
                for sz, ac, bc, zc in d["blocks_info"]:
                    if zc >= 1 and (ac + bc) >= 1:
                        tally_mixed_blocks[(sz, zc, ac % 2)] += 1

            # Print Z-base lines Z
            for e in range(7):
                for s in range(e + 1, 7):
                    # Check if {e, s} is a Z-base: label(e, s) == Z
                    if s in anchor_data[e]["z_edges"]:
                        # Block of s at e
                        b_s_at_e = anchor_data[e]["block_of_j"][s]
                        b_s_at_e_set = set(b_s_at_e)
                        zc_e = len(b_s_at_e_set & anchor_data[e]["z_edges"])
                        abc_e = len(b_s_at_e_set & (anchor_data[e]["a_edges"] | anchor_data[e]["b_edges"]))
                        mixed_e = 1 if (len(b_s_at_e) >= 2 and zc_e >= 1 and abc_e >= 1) else 0

                        # Block of e at s
                        b_e_at_s = anchor_data[s]["block_of_j"][e]
                        b_e_at_s_set = set(b_e_at_s)
                        zc_s = len(b_e_at_s_set & anchor_data[s]["z_edges"])
                        abc_s = len(b_e_at_s_set & (anchor_data[s]["a_edges"] | anchor_data[s]["b_edges"]))
                        mixed_s = 1 if (len(b_e_at_s) >= 2 and zc_s >= 1 and abc_s >= 1) else 0

                        Oe_mod2 = anchor_data[e]["O"] % 2
                        Os_mod2 = anchor_data[s]["O"] % 2

                        print(
                            f"Z e={e} s={s} Oe%2={Oe_mod2} Os%2={Os_mod2} "
                            f"mixed_e={mixed_e} mixed_s={mixed_s} zb_e={zc_e} zb_s={zc_s}",
                            flush=True,
                        )

                        tally_zbases_all[(Oe_mod2, Os_mod2)] += 1
                        if mixed_e == 1 and mixed_s == 1:
                            tally_zbases_both_mixed[(Oe_mod2, Os_mod2)] += 1

            # Solver checks
            if mode == "gf2":
                for e in anchors_list:
                    key_e = (
                        anchor_data[e]["pat"],
                        anchor_data[e]["kap"],
                        anchor_data[e]["z"],
                        anchor_data[e]["O"] % 2,
                        anchor_data[e]["mixed_count"] > 0,
                    )
                    rows, info = bs.build_rows(closed_stars, [e], True)
                    if rows is None:
                        print(f"G e={e} empty {info}", flush=True)
                        tally_verdicts[(key_e, "empty")] += 1
                    else:
                        verdict, rank, cert = ga.gf2_eliminate(rows)
                        cert_len = len(cert) if cert is not None else 0
                        print(f"G e={e} {verdict} rank {rank} certrows {cert_len}", flush=True)
                        tally_verdicts[(key_e, verdict)] += 1

                if all7_env:
                    t0_all7 = time.time()
                    rows7, info7 = bs.build_rows(closed_stars, list(range(7)), True)
                    if rows7 is None:
                        print(f"G7 empty {info7}", flush=True)
                    else:
                        verdict7, rank7, cert7 = ga.gf2_eliminate(rows7)
                        cert_len7 = len(cert7) if cert7 is not None else 0
                        dt_all7 = time.time() - t0_all7
                        print(f"G7 {verdict7} rank {rank7} certrows {cert_len7} (time {dt_all7:.1f}s)", flush=True)

            elif mode == "lp":
                for e in anchors_list:
                    key_e = (
                        anchor_data[e]["pat"],
                        anchor_data[e]["kap"],
                        anchor_data[e]["z"],
                        anchor_data[e]["O"] % 2,
                        anchor_data[e]["mixed_count"] > 0,
                    )
                    rows, info = bs.build_rows(closed_stars, [e], True)
                    if rows is None:
                        print(f"L e={e} empty {info}", flush=True)
                        tally_verdicts[(key_e, "empty")] += 1
                    else:
                        rows.drop(lambda f: f.endswith(".cap"))
                        st = sc.lp_status(rows, 60.0)
                        print(f"L e={e} status {st}", flush=True)
                        tally_verdicts[(key_e, f"status_{st}")] += 1

    finally:
        sc.score = orig_score

    # SUMMARY block
    print("SUMMARY")
    print("anchors (pattern, kappa, z, O mod 2, mixed>0):")
    for k, v in sorted(tally_anchors.items()):
        print(f"  {k}: {v}")
    print("mixed blocks (size, z, a mod 2):")
    for k, v in sorted(tally_mixed_blocks.items()):
        print(f"  {k}: {v}")
    print("Z-bases (mixed_e = mixed_s = 1) (Oe%2, Os%2):")
    for k, v in sorted(tally_zbases_both_mixed.items()):
        print(f"  {k}: {v}")
    print("Z-bases (all) (Oe%2, Os%2):")
    for k, v in sorted(tally_zbases_all.items()):
        print(f"  {k}: {v}")
    print("GF(2)/LP verdicts keyed by (pattern, kappa, z, O mod 2, mixed>0):")
    for k, v in sorted(tally_verdicts.items()):
        print(f"  {k}: {v}")
    print("draws:")
    print(f"  total: {draws_total}")
    print(f"  closed: {draws_closed}")
    print(f"  admissible: {draws_admissible}")
    print("rejected-not-allowed by offending pattern:")
    for k, v in sorted(tally_rejected_patterns.items()):
        print(f"  {k}: {v}")

    # Machine-readable output
    print(f"RAW_COUNTER_anchors = {dict(sorted(tally_anchors.items()))}")
    print(f"RAW_COUNTER_mixed_blocks = {dict(sorted(tally_mixed_blocks.items()))}")
    print(f"RAW_COUNTER_zbases_both_mixed = {dict(sorted(tally_zbases_both_mixed.items()))}")
    print(f"RAW_COUNTER_zbases_all = {dict(sorted(tally_zbases_all.items()))}")
    print(f"RAW_COUNTER_verdicts = {dict(sorted(tally_verdicts.items()))}")
    print(f"RAW_COUNTER_draws = {{'total': {draws_total}, 'closed': {draws_closed}, 'admissible': {draws_admissible}}}")
    print(f"RAW_COUNTER_rejected = {dict(sorted(tally_rejected_patterns.items()))}")


def main():
    if len(sys.argv) < 2:
        print("Usage: strat_orient.py census ... | force ...", file=sys.stderr)
        sys.exit(1)
    cmd = sys.argv[1]
    run(cmd, sys.argv[2:])


if __name__ == "__main__":
    main()
