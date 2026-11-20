"""Task 5 of prompt 33: the test repeated at the K-neighbour f.  EXPLORED.

  python3 -I scripts/z2_schoenberg/two_edge_check.py

No solvers.  For each of the 299 untwisted classes (star at e = 0) and each
of the two sampled stars at f = 1 of note 37 section 7.6 (star2 files,
subcases (i) and (ii), seeds 31001/31002), builds G_S at f from
intstep.global_star and tests G_t^{(n')} and G_t^{(safe)}, t = 1..10, in
both eigenspaces.  The 44-vertex union Gram of S_e + S_f is NOT built: its
400 cross pairs (20 + 20 vertices outside the other star) are not
determined by the two stars (see note 40).  Writes
two_edge_summary.json under ~/conway_scratch/schoenberg_20261031/.
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "z2_even_block"))
import schoenberg as sch  # noqa: E402
from class_check import load_classes, specs14, TOL  # noqa: E402
from intstep import global_star  # noqa: E402
from star_twist import stats as star_stats  # noqa: E402

OUTDIR = os.path.expanduser("~/conway_scratch/schoenberg_20261031")
STAR2 = os.path.join(OUTDIR, "..", "even_block_20261030", "intstep", "star2")
STAR2 = os.path.normpath(STAR2)


def main():
    t0 = time.time()
    classes = load_classes()
    untwisted = [c for c in classes if not star_stats(c)["twisted"]]
    assert len(untwisted) == 299
    twin = {x: x ^ 1 for x in range(14)}
    D_f = [z for z in range(14) if z // 2 != 1]
    fails = []
    margins = {}
    n_stars = 0
    for sub in ("i", "ii"):
        for j in range(299):
            with open(os.path.join(STAR2, f"s{sub}_{j:03d}.json")) as fh:
                s2 = json.load(fh)
            mu, nu = global_star(s2["mu"], s2["nu"], s2["kedges"], s2["free"])
            assert all(mu[mu[x]] == x and mu[x] != x for x in D_f)
            assert all(nu[nu[x]] == x and nu[x] != x for x in D_f)
            for spec, nprime, safe in specs14():
                _S, G = sch.formula_gram_maps(14, twin, (2, 3), D_f, mu, nu,
                                              spec, exact=False)
                for label, nn in (("nprime", nprime), ("safe", safe)):
                    mins = sch.gegenbauer_min_eigs(G, nn, 10)
                    key = (str(spec["theta"]), label)
                    cur = margins.setdefault(key, [9.0] * 10)
                    for t, mv in enumerate(mins):
                        cur[t] = min(cur[t], mv)
                        if mv < TOL:
                            fails.append((sub, j, str(spec["theta"]), label,
                                          t + 1, mv))
            n_stars += 1
    out = {"stars_at_f": n_stars, "failures": fails,
           "margins": {f"{k[0]}|{k[1]}": [round(x, 6) for x in v]
                       for k, v in sorted(margins.items())},
           "wall_s": round(time.time() - t0, 1)}
    with open(os.path.join(OUTDIR, "two_edge_summary.json"), "w") as fh:
        json.dump(out, fh, indent=1)
    print(json.dumps(out, indent=1), flush=True)


if __name__ == "__main__":
    main()
