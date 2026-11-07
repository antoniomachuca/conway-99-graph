"""Prompt 48, lead 3, method A: seven-anchor block configurations, counted by a DP (2026-11-06).

  python3 -I -B l3_enum_dp.py [OUTDIR]

Configuration: a graph K on the anchors 0..6 with maximum degree <= 2 (noKDeg3) and at least one
isolated vertex, and for every anchor its partition of the other six anchors into blocks.
Built-in constraints (bl2: singletons = K-neighbours; noBlockUnion3 / kdeg0_single):
  K-degree 2 -> (1,1,4), K-degree 1 -> (1,5) (one choice each);
  K-degree 0 -> (6) [1], (4,2) [15: the 2-block], (2,2,2) [15: perfect matchings]  = 31.
Constraint bp, partition form: a 2-block {s,s'} at e "claims" the triple {e,s,s'}; bp forbids the
2-block {e,s'} at s and {e,s} at s', i.e. no triple is claimed by two different anchors.
Constraint noAllPairs: K empty and all seven anchors (2,2,2) is excluded.
Counts per K-type (one labelled representative, components sorted), then per (n6, n42, n222).
The space size is also counted over all 2^21 labelled graphs (compare with method B).
"""
import json
import os
import sys
from collections import Counter, defaultdict
from itertools import combinations

OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser("~/conway_scratch/triangle_prop_p48/l3")
V = range(7)
EDGES = list(combinations(V, 2))
TRI = {frozenset(c): i for i, c in enumerate(combinations(V, 3))}


def signature(edges):
    nb = defaultdict(set)
    for u, v in edges:
        nb[u].add(v)
        nb[v].add(u)
    seen, sig = set(), []
    for v in V:
        if v in seen:
            continue
        comp, st = set(), [v]
        while st:
            x = st.pop()
            if x in comp:
                continue
            comp.add(x)
            st.extend(nb[x] - comp)
        seen |= comp
        ne = sum(1 for u, w in edges if u in comp)
        sig.append(("C" if ne == len(comp) and len(comp) >= 3 else "P", len(comp)))
    return tuple(sorted(sig))


def rep_edges(sig):
    """A labelled representative: components placed on consecutive vertices."""
    edges, start = [], 0
    for kind, m in sig:
        vs = list(range(start, start + m))
        edges += [(vs[i], vs[i + 1]) for i in range(m - 1)]
        if kind == "C":
            edges.append((vs[0], vs[-1]))
        start += m
    return edges


def choices(e):
    others = [v for v in V if v != e]
    out = [(0, 0)]  # (type, claim mask); type 0 = (6)
    for s, s2 in combinations(others, 2):
        out.append((1, 1 << TRI[frozenset((e, s, s2))]))
    def matchings(rest):
        if not rest:
            yield []
            return
        x = rest[0]
        for y in rest[1:]:
            r = [z for z in rest if z not in (x, y)]
            for m in matchings(r):
                yield [(x, y)] + m
    for m in matchings(others):
        mask = 0
        for x, y in m:
            mask |= 1 << TRI[frozenset((e, x, y))]
        out.append((2, mask))
    assert len(out) == 31
    return out


def count_rep(edges):
    deg = Counter()
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    iso = [v for v in V if deg[v] == 0]
    # triples that contain an anchor of index > i, for pruning the state
    later = [sum(1 << j for T, j in TRI.items() if max(T) > i) for i in V]
    states = {(0, 0, 0): 1}  # (mask, n42, n222) -> count
    for e in V:
        opts = choices(e) if e in iso else [(None, 0)]
        new = defaultdict(int)
        for (mask, n1, n2), c in states.items():
            for typ, cl in opts:
                if mask & cl:
                    continue
                m2 = (mask | cl) & later[e]
                new[(m2, n1 + (typ == 1), n2 + (typ == 2))] += c
        states = new
    res = Counter()
    for (mask, n1, n2), c in states.items():
        res[(len(iso) - n1 - n2, n1, n2)] += c
    return len(iso), res


def main():
    os.makedirs(OUT, exist_ok=True)
    labelled, space_direct = Counter(), 0
    for bits in range(1 << 21):
        deg = [0] * 7
        es = []
        ok = True
        for j in range(21):
            if bits >> j & 1:
                u, v = EDGES[j]
                deg[u] += 1
                deg[v] += 1
                if deg[u] > 2 or deg[v] > 2:
                    ok = False
                    break
                es.append((u, v))
        if not ok:
            continue
        nis = deg.count(0)
        if nis == 0:
            continue
        labelled[signature(es)] += 1
        space_direct += 31 ** nis
    print("K-types with an isolated vertex:", len(labelled), " labelled graphs:", sum(labelled.values()))
    print("configuration space size (direct over 2^21 graphs):", space_direct)
    total_surv, total_surv_nap, out = 0, 0, {}
    for sig in sorted(labelled, key=lambda s: (-sum(1 for k, m in s if m == 1), s)):
        edges = rep_edges(sig)
        assert signature(edges) == sig
        niso, res = count_rep(edges)
        allpairs = res.get((0, 0, 7), 0) if niso == 7 else 0
        surv = sum(res.values())
        name = "+".join(f"{k}{m}" for k, m in sig if m > 1) or "empty"
        out[name] = {"labelled": labelled[sig], "iso": niso, "space": 31 ** niso,
                     "bp_survivors": surv, "allpairs_bp": allpairs,
                     "by_pattern": {str(k): v for k, v in sorted(res.items())}}
        total_surv += labelled[sig] * surv
        total_surv_nap += labelled[sig] * (surv - allpairs)
        print(f"{name:10s} labelled {labelled[sig]:5d} iso {niso} space/rep {31**niso:12d} "
              f"bp-survivors/rep {surv:12d} all-(2,2,2) bp-survivors {allpairs}")
    print("labelled survivors (bp):", total_surv, " (bp and noAllPairs):", total_surv_nap)
    json.dump({"space_direct": space_direct, "types": out, "surv_bp": total_surv,
               "surv_bp_nap": total_surv_nap}, open(os.path.join(OUT, "dp.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
