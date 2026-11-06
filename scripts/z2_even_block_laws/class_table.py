"""Prompt 46 H2: the class table of the (5,1) stars (EXPLORED tool, 2026-11-06).

  python3 -I -B class_table.py [CLASSES.json] [TWIST.json] [OUT.jsonl]

Input: classes_n5c.json (318 records {mu, nu, orbit}); the ten local points are the points of
the five free lines, free line j = {2j, 2j+1}, x' = x ^ 1. The K line is not in the data; it
contributes 2 points to Fix_e (kappa_e = 1).

Per class: labels (A: mu twin only, B: nu twin only, Z: neither), free Fix computed twice
(from the lists, and from the diagonal of the product of the permutation matrices), f_e,
the half-Fix lines and D_e, the lines with both points in Fix, twisted; checked against
twist_n5c.json (twisted, f, fix_tau).
"""
import json
import sys
from collections import Counter

import numpy as np

D = "/Users/antoniomachuca/conway_scratch/even_block_20261030/intstep/"
CL = sys.argv[1] if len(sys.argv) > 1 else D + "classes_n5c.json"
TW = sys.argv[2] if len(sys.argv) > 2 else D + "twist_n5c.json"
OUT = sys.argv[3] if len(sys.argv) > 3 else "/Users/antoniomachuca/conway_scratch/even_block_p46/class_table.jsonl"


def perm_matrix(h):
    P = np.zeros((10, 10), dtype=int)
    for x in range(10):
        P[h[x], x] = 1
    return P


def main():
    data = json.load(open(CL))
    assert data["nfree"] == 5 and data["connected"] is True
    C = data["classes"]
    TWS = json.load(open(TW))
    assert len(C) == len(TWS) == 318
    cnt = Counter()
    star_cnt = Counter()
    bad = 0
    with open(OUT, "w") as fh:
        for i, c in enumerate(C):
            mu, nu = c["mu"], c["nu"]
            for h in (mu, nu):
                assert sorted(h) == list(range(10))
                assert all(h[x] != x and h[h[x]] == x for x in range(10)), "not a fpf involution"
            assert not any(mu[2 * j] == 2 * j + 1 and nu[2 * j] == 2 * j + 1 for j in range(5)), \
                "a free line twin under both"
            lab = "".join("A" if mu[2 * j] == 2 * j + 1 else "B" if nu[2 * j] == 2 * j + 1 else "Z"
                          for j in range(5))
            fix1 = {x for x in range(10) if mu[x] == nu[x]}
            prod = perm_matrix(mu) @ perm_matrix(nu)
            fix2 = {x for x in range(10) if prod[x, x] == 1}
            assert fix1 == fix2
            f = len(fix1) // 2
            assert len(fix1) == 2 * f
            assert all(mu[x] != x ^ 1 for x in fix1)
            half = [j for j in range(5) if len({2 * j, 2 * j + 1} & fix1) == 1]
            full = [j for j in range(5) if {2 * j, 2 * j + 1} <= fix1]
            tw = any(nu[x] == mu[x ^ 1] and nu[x ^ 1] == mu[x] for x in range(10))
            fix_tau = all((x ^ 1) in fix1 for x in fix1)
            assert fix_tau == (len(half) == 0)
            assert len(half) % 2 == 0
            t = TWS[i]
            if (t["cls"], t["twisted"], t["f"], t["fix_tau"]) != (i, tw, f, fix_tau):
                bad += 1
            rec = {"cls": i, "orbit": c["orbit"], "twisted": tw, "labels": lab,
                   "fix": sorted(fix1), "f": f, "half": half, "D": len(half), "full": full,
                   "mu": mu, "nu": nu}
            fh.write(json.dumps(rec) + "\n")
            cnt[(tw, f, len(half))] += 1
            star_cnt[(tw, f, len(half))] += c["orbit"]
    print(f"classes {len(C)}, mismatches with twist_n5c.json: {bad}")
    print("(twisted, f_e, D_e): classes / stars")
    for k in sorted(cnt):
        print(f"  {k}: {cnt[k]} / {star_cnt[k]}")


if __name__ == "__main__":
    main()
