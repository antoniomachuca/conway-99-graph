"""Random star-map data on a few matching edges, as x-units for the Lean residual CNF (probe).

For each fixed edge i, one involution mu and one involution nu is drawn for the point 2i
(the point 2i+1 gets t mu t and t nu t, as docs/hZ2_twin.md section 2 requires).  A draw is kept
only if the cross identity holds between fixed edges and the x-values read from the two rules
agree everywhere (docs/hz2_paths/01_twin.md).  Modes:
  twin     mu = nu = t on every fixed edge
  defect1  twin except one random 2-swap in mu at the first edge (nu adjusted by rejection)
  random   uniform fixed-point-free involutions, rejected until valid and not twin
Output: one x-units file per draw (xvar y z = 1 + 84 min + max).  A solver verdict is EXPLORED.

Usage: python3 -I scripts/z2_starmap_random.py OUTDIR SEED COUNT EDGES   e.g. EDGES=0,1,2
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import z2_starmap_probe as sm  # noqa: E402

NE, t = sm.NE, sm.t


def rand_inv(points, rng):
    pts = points[:]
    rng.shuffle(pts)
    m = {}
    for a, b in zip(pts[::2], pts[1::2]):
        m[a], m[b] = b, a
    return m


def twin_inv(points):
    return {x: t(x) for x in points}


def extend(maps, edges):
    full = {}
    for i in edges:
        m = maps[i]
        full[2 * i] = m
        full[2 * i + 1] = {x: t(m[t(x)]) for x in m}
    return full


def units(mu, nu, edges):
    u = {}
    for y, (p, q) in enumerate(NE):
        for z, (r, s) in enumerate(NE):
            if y >= z:
                continue
            for (a, b) in ((p, q), (q, p)):
                if a // 2 not in edges:
                    continue
                for (c, d) in ((r, s), (s, r)):
                    if a == c:
                        val = int(d == mu[a][b])
                    elif c == t(a):
                        val = int(d == t(nu[a][b]))
                    else:
                        continue
                    if u.get((y, z), val) != val:
                        return None
                    u[(y, z)] = val
    return u


def draw(mode, edges, rng):
    while True:
        mu, nu = {}, {}
        for i in edges:
            pts = [x for x in range(14) if x // 2 != i]
            if mode == "twin":
                mu[i], nu[i] = twin_inv(pts), twin_inv(pts)
            elif mode == "defect1" and i == edges[0]:
                m = twin_inv(pts)
                a, b = rng.sample([x for x in pts if x % 2 == 0], 2)  # rewire a<->b, a'<->b'
                m[a], m[b], m[t(a)], m[t(b)] = b, a, t(b), t(a)
                mu[i], nu[i] = m, rand_inv(pts, rng) if rng.random() < 0.5 else twin_inv(pts)
            elif mode == "defect1":
                mu[i], nu[i] = twin_inv(pts), twin_inv(pts)
            else:
                mu[i], nu[i] = rand_inv(pts, rng), rand_inv(pts, rng)
        MU, NU = extend(mu, edges), extend(nu, edges)
        ok = all(MU[p][x] != x and NU[p][x] != x for p in MU for x in MU[p])
        ok = ok and all(MU[p][MU[p][x]] == x and NU[p][NU[p][x]] == x for p in MU for x in MU[p])
        if not ok:
            continue
        cross = all((NU[p][u] == t(u)) == (MU[u][p] == t(p))
                    for p in MU for u in MU if u // 2 != p // 2)
        if not cross:
            continue
        if mode == "random" and all(MU[p][x] == t(x) for p in MU for x in MU[p]):
            continue
        u = units(MU, NU, set(edges))
        if u is not None:
            nontwin = sum(1 for p in MU for x in MU[p] if MU[p][x] != t(x) or NU[p][x] != t(x))
            return u, nontwin


def main():
    out, seed, count, edges = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), \
        [int(e) for e in sys.argv[4].split(",")]
    rng = random.Random(seed)
    plan = [("twin", 1)] + [("defect1", 3)] + [("random", count)]
    for mode, n in plan:
        for k in range(n):
            u, nontwin = draw(mode, edges, rng)
            name = f"{mode}{k:02d}"
            with open(os.path.join(out, f"rx_{name}.txt"), "w") as f:
                f.writelines(f"{(1 + 84 * y + z) if v else -(1 + 84 * y + z)} 0\n"
                             for (y, z), v in sorted(u.items()))
            print(name, "x-units", len(u), "non-twin map values", nontwin)


if __name__ == "__main__":
    main()
