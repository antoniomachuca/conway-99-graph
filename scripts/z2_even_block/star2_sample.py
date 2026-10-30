"""Random stars at the second anchor f = 1 for the two-anchor runs of intstep.py.  EXPLORED tool.

  python3 -I star2_sample.py SUBCASE N SEED OUTDIR

SUBCASE i: f has pattern (5,1) with the same T = edges 2..6 (K-edge 0 only).  SUBCASE ii: f has
pattern (4,1,1): a second K-edge g, uniform in T, and one 4-block on T - {g}.  Each star is a
uniform admissible pair of perfect matchings on the local points of the free edges (no edge twin
in both maps, edge graph connected, no twisted edge: nu(x) = mu(x') and nu(x') = mu(x) for no x,
Conway/Z2Twist.lean `no_twist`), by rejection.  Writes OUTDIR/s{SUBCASE}_{j:03d}.json for
j < N in the format intstep.py reads ("mu", "nu", "kedges", "free").
"""
import json
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from star_classes import connected  # noqa: E402

T = [2, 3, 4, 5, 6]


def random_matching(rng, n2):
    pts = list(range(n2))
    rng.shuffle(pts)
    f = [0] * n2
    for i in range(0, n2, 2):
        a, b = pts[i], pts[i + 1]
        f[a], f[b] = b, a
    return f


def twisted(mu, nu):
    return any(nu[x] == mu[x ^ 1] and nu[x ^ 1] == mu[x] for x in range(len(mu)))


def admissible(rng, n):
    while True:
        mu, nu = random_matching(rng, 2 * n), random_matching(rng, 2 * n)
        if any(mu[2 * j] == 2 * j + 1 and nu[2 * j] == 2 * j + 1 for j in range(n)):
            continue
        if twisted(mu, nu):
            continue
        if connected(n, mu, nu):
            return mu, nu


def main():
    sub, n, seed, outdir = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    os.makedirs(outdir, exist_ok=True)
    rng = random.Random(seed)
    for j in range(n):
        if sub == "i":
            kedges, free = [0], T
        else:
            g = rng.choice(T)
            kedges, free = [0, g], [s for s in T if s != g]
        mu, nu = admissible(rng, len(free))
        rec = {"mu": mu, "nu": nu, "kedges": kedges, "free": free, "subcase": sub, "seed": seed, "j": j}
        with open(os.path.join(outdir, f"s{sub}_{j:03d}.json"), "w") as fh:
            json.dump(rec, fh)


if __name__ == "__main__":
    main()
