"""Star-map configurations of hZ2 (docs/hz2_paths/01_twin.md) as unit cuts on the quotient CNF.

The star maps mu_p, nu_p (docs/hZ2_twin.md section 2) fix X on every pair of far vertices
whose edge sets meet:
    {p, u} ~ {p, v}   iff v = mu_p(u)
    {p, u} ~ {p', w}  iff w = t(nu_p(u))
So they fix Q and S on the 441 orbit pairs with Mq >= 1.  This script builds that partial X
for an edge-circulant family, checks it (symmetry, flip invariance, the two rules agree where
both apply, X(y, flip y) = 0, row counts), and writes unit clauses on the P, B, s variables of
scripts/z2_quotient_cnf.py.  A solver verdict on quotient CNF + units is EXPLORED.

Points of N(a) are 2 j + b (edge j, end b), twin t(x) = x ^ 1, as in Conway/Z2Quotient.lean.

Usage:
  python3 -I scripts/z2_starmap_probe.py check
  python3 -I scripts/z2_starmap_probe.py units MAP.json OUTDIR   (MAP = z2_quotient.cnf.map.json)
"""
import itertools
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import z2_quotient_cnf as zq  # noqa: E402

NE = zq.NE_PAIRS
IDX = {pq: i for i, pq in enumerate(NE)}
t = lambda x: x ^ 1


def pt(j, b):
    return 2 * (j % 7) + b


def circulant_map(i, shift, cross):
    """Involution of N_p (p on edge i): twin on every edge except i+shift[0], i+shift[1],
    which are wired (e1, b) <-> (e2, b) (cross=False) or (e1, b) <-> (e2, 1-b) (cross=True)."""
    e1, e2 = (i + shift[0]) % 7, (i + shift[1]) % 7
    m = {}
    for j in range(7):
        if j == i:
            continue
        for b in (0, 1):
            if j == e1:
                m[pt(j, b)] = pt(e2, 1 - b if cross else b)
            elif j == e2:
                m[pt(j, b)] = pt(e1, 1 - b if cross else b)
            else:
                m[pt(j, b)] = pt(j, 1 - b)
    return m


def family(mu_cross, nu_cross):
    mu = {p: circulant_map(p // 2, (1, 2), mu_cross) for p in range(14)}
    nu = {p: circulant_map(p // 2, (-1, -2), nu_cross) for p in range(14)}
    return mu, nu


def check_maps(mu, nu):
    for p in range(14):
        Np = [x for x in range(14) if x // 2 != p // 2]
        for m in (mu[p], nu[p]):
            assert sorted(m) == Np and all(m[m[x]] == x and m[x] != x for x in Np)
        assert all(mu[t(p)][x] == t(mu[p][t(x)]) for x in Np)  # mu_{p'} = t mu_p t
        assert all(nu[t(p)][x] == t(nu[p][t(x)]) for x in Np)
        for u in Np:  # cross identity: nu_p(u) = u' iff mu_u(p) = p'
            assert (nu[p][u] == t(u)) == (mu[u][p] == t(p))


def partial_X(mu, nu):
    """X[y][z] in {0, 1} for edge-meeting pairs, None for edge-disjoint ones."""
    X = [[None] * 84 for _ in range(84)]
    for y, (p, u) in enumerate(NE):
        for z, (q, v) in enumerate(NE):
            if y == z:
                X[y][z] = 0
                continue
            vals = set()
            for (a, b) in ((p, u), (u, p)):
                for (c, d) in ((q, v), (v, q)):
                    if a == c:                      # share point a
                        vals.add(int(d == mu[a][b]))
                    elif c == t(a):                 # meet through the twin of a
                        vals.add(int(d == t(nu[a][b])))
            if vals:
                assert len(vals) == 1, (NE[y], NE[z], vals)
                X[y][z] = vals.pop()
    flip = [IDX[tuple(sorted((t(p), t(q))))] for (p, q) in NE]
    for y in range(84):
        for z in range(84):
            if X[y][z] is not None:
                assert X[z][y] == X[y][z]
                assert X[flip[y]][flip[z]] == X[y][z]
        assert X[y][flip[y]] == 0
        known = [X[y][z] for z in range(84) if X[y][z] is not None]
        assert sum(known) <= 12
    return X, flip


def quotient_part(X, flip):
    reps = zq.REP_TAB
    Q, S = {}, {}
    for o, w in itertools.combinations(range(42), 2):
        a, b = X[reps[o]][reps[w]], X[reps[o]][flip[reps[w]]]
        if a is None:
            assert b is None
            continue
        Q[o, w] = a + b
        S[o, w] = a - b
    return Q, S


def summary(name, mu, nu):
    check_maps(mu, nu)
    X, flip = partial_X(mu, nu)
    Q, S = quotient_part(X, flip)
    d = zq.conway_data()
    mates = [(o, w) for (o, w) in Q if d["Mq"][o][w] == 2]
    twos = [k for k, v in Q.items() if v == 2]
    rows2 = [sum(1 for (o, w) in twos if r in (o, w)) for r in range(42)]
    rowsum = [sum(v for (o, w), v in Q.items() if r in (o, w)) for r in range(42)]
    nonmate2 = sum(1 for k in twos if d["Mq"][k[0]][k[1]] == 1)
    print(f"{name}: fixed pairs {len(Q)} (mates {len(mates)}), Q=2 on mates "
          f"{sum(1 for k in mates if Q[k] == 2)}, Q=2 on one-edge pairs {nonmate2}, "
          f"rows with two 2s {sum(1 for r in rows2 if r > 1)}, max known row sum {max(rowsum)}")
    return Q, S


FAMILIES = {"par_par": (False, False), "cross_cross": (True, True),
            "par_cross": (False, True), "cross_par": (True, False)}


def main():
    cmd = sys.argv[1]
    if cmd == "check":
        for name, (mc, nc) in FAMILIES.items():
            summary(name, *family(mc, nc))
    elif cmd == "units":
        vm = json.load(open(sys.argv[2]))
        out = sys.argv[3]
        for name, (mc, nc) in FAMILIES.items():
            Q, S = summary(name, *family(mc, nc))
            units = []
            for (o, w), q in Q.items():
                key = f"{o},{w}"
                units.append(vm["P"][key] if q == 2 else -vm["P"][key])
                units.append(vm["B"][key] if q == 1 else -vm["B"][key])
                if q == 1:
                    units.append(vm["s"][key] if S[o, w] == 1 else -vm["s"][key])
            with open(f"{out}/units_{name}.txt", "w") as f:
                f.writelines(f"{u} 0\n" for u in units)
            print(f"  {len(units)} units -> {out}/units_{name}.txt")


if __name__ == "__main__":
    main()
