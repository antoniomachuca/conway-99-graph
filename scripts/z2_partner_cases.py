"""Case split of hZ2 by the partner orbit of one distinguished orbit (docs/hZ2_block_analysis.md §7).

W(B7) = 2^7 x| S7 acts on the 14 points i^a (edge i in 0..6, end a in {0,1}): a permutation s of
the edges and a flip vector e send i^a to s(i)^(a xor e_i).  It acts on the 84 pairs and on the
42 flip-orbits of pairs, and it commutes with the global flip (the involution tau0).  This script
computes the orbits of the stabilizer of O0 = {1^0 2^0, 1^1 2^1} (edges 0 and 1 here) on the
other 41 orbits, by enumerating all 645120 group elements.

Status: EXPLORED (exact finite group computation; not a Lean proof).
Run: python3 -I scripts/z2_partner_cases.py
"""
import itertools


def pair_orbit(p, q):
    """The flip-orbit of the pair {p, q} of points (i, a)."""
    a = frozenset([p, q])
    b = frozenset([(p[0], 1 - p[1]), (q[0], 1 - q[1])])
    return frozenset([a, b])


points = [(i, a) for i in range(7) for a in range(2)]
pairs = [(p, q) for p, q in itertools.combinations(points, 2) if p[0] != q[0]]
orbits = sorted({pair_orbit(p, q) for p, q in pairs}, key=lambda o: sorted(map(sorted, o)))
assert len(pairs) == 84 and len(orbits) == 42
O0 = pair_orbit((0, 0), (1, 0))


def act(s, e, orbit):
    pr = next(iter(orbit))
    (i, a), (j, b) = sorted(pr)
    return pair_orbit((s[i], a ^ e[i]), (s[j], b ^ e[j]))


reach = {o: {o} for o in orbits}
stab = 0
for s in itertools.permutations(range(7)):
    for e in itertools.product(range(2), repeat=7):
        if act(s, e, O0) != O0:
            continue
        stab += 1
        for o in orbits:
            reach[o].add(act(s, e, o))
classes = {frozenset(v) for o, v in reach.items() if o != O0}


def edge_pair(o):
    pr = next(iter(o))
    return frozenset(p[0] for p in pr)


print("order of the stabilizer of O0:", stab)
for c in sorted(classes, key=len):
    types = {len(edge_pair(o) & edge_pair(O0)) for o in c}
    print(f"class of size {len(c)}: shared edges with O0 = {sorted(types)}")
