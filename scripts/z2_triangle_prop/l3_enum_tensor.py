"""Prompt 48, lead 3, method B: the same counts as l3_enum_dp.py, by an independent method (2026-11-06).

  python3 -I -B l3_enum_tensor.py [OUTDIR]

Shares no code with method A. The bp rule is read as a binary compatibility between two isolated
anchors e, f: their chosen 2-blocks must not both lie on one 3-set {e, f, x}, i.e. not
({f,x} is a 2-block at e and {e,x} is a 2-block at f). For each type vector (type per isolated
anchor: 0 = (6), 1 = (4,2), 2 = (2,2,2)) the compatible tuples are counted by explicit loops over
all but the last three isolated anchors and numpy einsum over the last three.
For K empty the count depends only on the multiset of types (S7 acts on anchors and on the rule);
one sorted vector per multiset is counted and multiplied by the multinomial coefficient.
The number of labelled copies of a K-type is 7!/|Aut(K)| with Aut(K) found by brute force over S7.
"""
import json
import math
import os
import sys
from itertools import permutations

import numpy as np

OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser("~/conway_scratch/triangle_prop_p48/l3")

# K-types with an isolated vertex: (paths as vertex counts, cycles as vertex counts)
TYPES = []
def parts(n, mx):
    if n == 0:
        yield []
        return
    for m in range(min(n, mx), 0, -1):
        for rest in parts(n - m, m):
            yield [m] + rest
for total in range(0, 7):           # vertices covered by components of size >= 2
    for comps in parts(total, 7):
        if any(c == 1 for c in comps):
            continue
        # each component of size m >= 3 can be a path or a cycle; size 2 only a path
        def kinds(cs):
            if not cs:
                yield []
                return
            for k in (("P", "C") if cs[0] >= 3 else ("P",)):
                for r in kinds(cs[1:]):
                    yield [(k, cs[0])] + r
        for ks in kinds(comps):
            TYPES.append(tuple(sorted(ks)))
TYPES = sorted(set(TYPES))


def build(sig):
    adjs, v = set(), 0
    for k, m in sig:
        for i in range(m - 1):
            adjs.add((v + i, v + i + 1))
        if k == "C":
            adjs.add((v, v + m - 1))
        v += m
    return {frozenset(e) for e in adjs}


def aut_order(E):
    return sum(1 for p in permutations(range(7)) if {frozenset((p[a], p[b])) for a, b in map(tuple, E)} == E)


def domain(e, typ):
    """List of choices at isolated anchor e of the given type; a choice = set of 2-blocks (frozensets)."""
    others = [x for x in range(7) if x != e]
    if typ == 0:
        return [frozenset()]
    pairs = [frozenset((others[i], others[j])) for i in range(6) for j in range(i + 1, 6)]
    if typ == 1:
        return [frozenset([p]) for p in pairs]
    pms = set()
    for p in permutations(others):
        pms.add(frozenset(frozenset(p[2 * i:2 * i + 2]) for i in range(3)))
    return sorted(pms, key=lambda s: sorted(sorted(x) for x in s))


def compatible(e, ce, f, cf):
    for x in range(7):
        if x in (e, f):
            continue
        if frozenset((f, x)) in ce and frozenset((e, x)) in cf:
            return False
    return True


def count_vector(iso, types):
    doms = [domain(e, t) for e, t in zip(iso, types)]
    m = len(iso)
    C = {}
    for i in range(m):
        for j in range(i + 1, m):
            C[i, j] = np.array([[1 if compatible(iso[i], a, iso[j], b) else 0 for b in doms[j]]
                                for a in doms[i]], dtype=np.int64)
    tail = list(range(max(0, m - 3), m))
    head = list(range(0, max(0, m - 3)))
    total = 0

    def rec(k, chosen):
        nonlocal total
        if k == len(head):
            us = []
            for t in tail:
                u = np.ones(len(doms[t]), dtype=np.int64)
                for h, ch in zip(head, chosen):
                    u = u * C[h, t][ch]
                us.append(u)
            if len(tail) == 0:
                total += 1
            elif len(tail) == 1:
                total += int(us[0].sum())
            elif len(tail) == 2:
                total += int(np.einsum("a,b,ab->", us[0], us[1], C[tail[0], tail[1]]))
            else:
                a, b, c = tail
                total += int(np.einsum("x,y,z,xy,xz,yz->", us[0], us[1], us[2],
                                       C[a, b], C[a, c], C[b, c]))
            return
        for ch in range(len(doms[head[k]])):
            if all(C[head[i], head[k]][chosen[i], ch] for i in range(k)):
                rec(k + 1, chosen + [ch])

    rec(0, [])
    return total


def main():
    os.makedirs(OUT, exist_ok=True)
    out, space, surv, surv_nap = {}, 0, 0, 0
    for sig in TYPES:
        E = build(sig)
        deg = [sum(1 for e in E if v in e) for v in range(7)]
        iso = [v for v in range(7) if deg[v] == 0]
        if not iso:
            continue
        nlab = math.factorial(7) // aut_order(E)
        by = {}
        if len(iso) == 7:
            for n2 in range(8):
                for n1 in range(8 - n2):
                    n0 = 7 - n1 - n2
                    vec = [0] * n0 + [1] * n1 + [2] * n2
                    mult = math.factorial(7) // (math.factorial(n0) * math.factorial(n1) * math.factorial(n2))
                    by[(n0, n1, n2)] = mult * count_vector(iso, vec)
        else:
            from itertools import product
            for vec in product(range(3), repeat=len(iso)):
                key = (vec.count(0), vec.count(1), vec.count(2))
                by[key] = by.get(key, 0) + count_vector(iso, list(vec))
        name = "+".join(f"{k}{m}" for k, m in sig) or "empty"
        s = sum(by.values())
        ap = by.get((0, 0, 7), 0) if len(iso) == 7 else 0
        space += nlab * 31 ** len(iso)
        surv += nlab * s
        surv_nap += nlab * (s - ap)
        out[name] = {"labelled": nlab, "iso": len(iso), "bp_survivors": s, "allpairs_bp": ap,
                     "by_pattern": {str(k): v for k, v in sorted(by.items())}}
        print(f"{name:10s} labelled {nlab:5d} iso {len(iso)} bp-survivors/rep {s:12d} all-(2,2,2) bp-survivors {ap}")
    print("K-types with an isolated vertex:", len(out))
    print("configuration space size (7!/|Aut| formula):", space)
    print("labelled survivors (bp):", surv, " (bp and noAllPairs):", surv_nap)
    json.dump({"space_formula": space, "types": out, "surv_bp": surv, "surv_bp_nap": surv_nap},
              open(os.path.join(OUT, "tensor.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
