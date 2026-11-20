# Copied 2026-11-05 from /Users/antoniomachuca/conway_scratch/partner_cycles_20261105/partner_cycles.py, unchanged otherwise.
"""Screen: cycle structure of the partner/mate graph on the bases, on the 363 control involutions.

For each far orbit o (rep vertex NE[rep[o]] = (p, q), points of N(a), line = point // 2),
base(o) = {p // 2, q // 2}.  The partner of o is the orbit o' with Q[o][o'] == 2.
Partner pairs give a 2-regular multigraph on the C(m, 2) bases; loops are the kind-2 bases.
Checks: |loops| == len(K); every base has exactly two orbits; partner is an involution.
Reports per graph: |K|, the multiset of component sizes (in bases), and D' parity checks.
"""
import pickle
import sys
from collections import Counter, defaultdict

PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"


def analyse(e):
    m, NE, rep, Q, flip, X = e["m"], e["NE"], e["rep"], e["Q"], e["flip"], e["X"]
    no = len(rep)
    base = []
    for o in range(no):
        p, q = NE[rep[o]]
        base.append(frozenset((p // 2, q // 2)))
    orbits_of = defaultdict(list)
    for o in range(no):
        orbits_of[base[o]].append(o)
    assert all(len(v) == 2 for v in orbits_of.values()), "base without two orbits"
    assert len(orbits_of) == m * (m - 1) // 2
    partner = []
    for o in range(no):
        two = [o2 for o2 in range(no) if Q[o][o2] == 2]
        assert len(two) == 1, ("partner not unique", o, two)
        partner.append(two[0])
    assert all(partner[partner[o]] == o and partner[o] != o for o in range(no))
    # independent partner check from the residual: common neighbours of y and t(y)
    for o in range(no):
        y = rep[o]
        ty = flip[y]
        common = [z for z in range(len(NE)) if X[y][z] and X[ty][z]]
        assert len(common) == 2 and flip[common[0]] == common[1], ("partner check", o, common)
        po = [o2 for o2 in range(no) if rep[o2] in common or flip[rep[o2]] in common]
        assert po == [partner[o]], ("partner mismatch", o, po, partner[o])
    mate = {}
    for b, (o1, o2) in orbits_of.items():
        mate[o1], mate[o2] = o2, o1
    loops = sum(1 for o in range(no) if partner[o] == mate[o]) // 2
    Kset = {frozenset(k) for k in e["K"]}
    loopbases = {base[o] for o in range(no) if partner[o] == mate[o]}
    assert loopbases == Kset, ("loops != K", loopbases ^ Kset)
    # components of the base multigraph
    seen, sizes = set(), []
    for b in orbits_of:
        if b in seen:
            continue
        stack, comp = [b], set()
        while stack:
            c = stack.pop()
            if c in comp:
                continue
            comp.add(c)
            for o in orbits_of[c]:
                stack.append(base[partner[o]])
        seen |= comp
        sizes.append(len(comp))
    # colour-change count D for the labelling label(point) = point % 2
    def colour(o):
        p, q = NE[rep[o]]
        return (p % 2) ^ (q % 2)
    D = sum(1 for o in range(no) if o < partner[o] and colour(o) != colour(partner[o]))
    kinds = Counter()
    for o in range(no):
        inter = len(base[o] & base[partner[o]])
        kinds[inter] += 1
    return {
        "K": len(Kset),
        "sizes": tuple(sorted(sizes)),
        "D": D,
        "kinds_orbits": dict(sorted(kinds.items())),
    }


def main():
    d = pickle.load(open(PKL, "rb"))
    table = Counter()
    for e in d:
        r = analyse(e)
        nb = e["m"] * (e["m"] - 1) // 2
        assert sum(r["sizes"]) == nb
        assert (nb - r["D"]) % 2 == 0 or True  # reported, not asserted
        key = (e["graph"], r["K"], r["sizes"], r["D"] % 2, tuple(r["kinds_orbits"].items()))
        table[key] += 1
    for key, n in sorted(table.items()):
        g, K, sizes, Dpar, kinds = key
        sz = Counter(sizes)
        print(f"{g:8s} invol={n:4d} |K|={K:3d} comp_sizes={dict(sorted(sz.items()))} "
              f"D_mod2={Dpar} orbit_kinds(shared lines:count)={dict(kinds)}")


if __name__ == "__main__":
    main()
