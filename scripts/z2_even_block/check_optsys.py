"""optsys.py against global_anchor.py at m = 7 (prompt 31b).  EXPLORED tool.

  python3 -I check_optsys.py KSPEC ANCHORS NCASES SEED

Draws stars with global_anchor.draw_stars, builds both systems with pins, and compares the rows
other than the capacity rows (global_anchor) and the G3 rows (optsys) as multisets of
(family, rhs, coefficients).  Also re-runs the GF(2) elimination on the optsys rows.
"""
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "z2_q0_global"))
import global_anchor as ga  # noqa: E402
import optsys as osy  # noqa: E402


def key_rows(rows, skip):
    out = Counter()
    for r in range(len(rows.fam)):
        fam = rows.fam[r].split(".")[-1]
        if fam in skip:
            continue
        acc = Counter()
        for c, v in zip(rows.cols[r], rows.vals[r]):
            acc[c] += v
        out[(rows.fam[r], rows.rhs[r], tuple(sorted((c, v) for c, v in acc.items() if v)))] += 1
    return out


def main():
    import random
    kspec, aspec, ncases, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    K = ga.parse_k(kspec)
    anchors = [int(t) for t in aspec.split(",")]
    rng = random.Random(seed)
    for case in range(ncases):
        while True:
            a, stars = ga.draw_stars(K, rng)
            if all(ga.build_options(stars, e, ga.sat_of(K, e))[4] == 0 for e in anchors):
                break
        r1, _, info = ga.build(K, stars, anchors)
        ans = [osy.Anchor(7, e, stars[2 * e][0], stars[2 * e][1], ga.sat_of(K, e), True, stars=stars)
               for e in anchors]
        r2, bases, nl = osy.build(7, 14, ans)
        k1, k2 = key_rows(r1, {"cap"}), key_rows(r2, {"G3"})
        v1, rk1, _ = ga.gf2_eliminate(r1)
        v2, rk2, cert = osy.gf2_eliminate(r2)
        print(f"case {case} K {sorted(K)} anchors {anchors}: vars {r1.nvar} / {r2.nvar}, "
              f"rows (no cap / no G3) {sum(k1.values())} / {sum(k2.values())}, equal {k1 == k2}; "
              f"GF(2) ga {v1} rank {rk1} (with cap), optsys {v2} rank {rk2}"
              + (f" cert {osy.cert_summary(r2, cert)}" if cert else ""), flush=True)


if __name__ == "__main__":
    main()
