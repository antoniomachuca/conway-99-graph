#!/usr/bin/env python3
import sys, random, json
from collections import Counter

sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/finalw_p65")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/exhaust_p64")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/exhaust_p64/lib")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/cross_p57")
sys.path.insert(0, "/Users/antoniomachuca/conway_scratch/theo_p62")

import s4_chain as CH
import sound64 as S
import t_common as TC
import t2b_cell as T2B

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

total_processed = 0
odd_subgraph_kills = 0 # b_odd % 2 == 1
b_odd_hist = Counter()
b_even_hist = Counter()
b_total_hist = Counter()
parity_joint_hist = Counter()

for r, seed, target_c4 in RUNS:
    rng = random.Random(seed)
    c4_seen = 0
    while c4_seen < target_c4:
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

        tw = T2B.to_theo34_witness(r, cfgs, tau)
        TC.prime_witness(tw)
        rows = TC.measure_witness(tw)

        c4_seen += 1
        total_processed += 1

        b_even = 0
        b_odd = 0
        for o in range(42):
            mo = rows[o]
            is_bad = (mo["sum_s-"] % 4 == 2)
            if is_bad:
                if o % 2 == 0:
                    b_even += 1
                else:
                    b_odd += 1

        b_total = b_even + b_odd
        b_even_hist[b_even] += 1
        b_odd_hist[b_odd] += 1
        b_total_hist[b_total] += 1
        parity_joint_hist[(b_even % 2, b_odd % 2)] += 1

        if b_odd % 2 == 1:
            odd_subgraph_kills += 1

    print(f"Cell r{r:02d} done: {c4_seen} records, running odd kills: {odd_subgraph_kills}/{total_processed} ({odd_subgraph_kills/total_processed*100:.2f}%)")

print("=" * 60)
print(f"TOTAL AUDITED SYSA RECORDS: {total_processed}")
print(f"Records with b_odd ODD (Theorem 1 kills): {odd_subgraph_kills} ({odd_subgraph_kills/total_processed*100:.2f}%)")
print(f"Parity joint distribution (b_even % 2, b_odd % 2): {dict(parity_joint_hist)}")
print(f"b_odd histogram: {dict(sorted(b_odd_hist.items()))}")
print(f"b_even histogram: {dict(sorted(b_even_hist.items()))}")
print(f"b_total histogram: {dict(sorted(b_total_hist.items()))}")
