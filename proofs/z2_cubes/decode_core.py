#!/usr/bin/env python3
"""Decode a drat-trim core of a Lean-exported hZ2 CNF (cnfZ2b, optionally + cube units).

Usage: python3 -I decode_core.py CNF CORE LEANDIR [--json OUT]

CNF is the exact Lean export the solver saw, CORE the `drat-trim -c` output, LEANDIR the
directory written by `audit_export.lean` (far.tsv, specs.tsv, blocks.txt).  Every core clause is
located in CNF by its literal set; the clause index then names the block of `Cnf.cnfZ2` it comes
from (andClauses, flipClauses, unitClauses, the counter block of one spec, the two subcase units
of cnfZ2b, or a cube unit).  The script only reads files; it proves nothing.
"""
import json
import sys
from collections import Counter, defaultdict


def load_far(d):
    far = {}
    for line in open(f"{d}/far.tsv"):
        y, p, q, f = map(int, line.split("\t"))
        far[y] = (p, q, f)
    return far


def load_specs(d):
    specs = []
    for line in open(f"{d}/specs.tsv"):
        t = line.rstrip("\n").split("\t")
        specs.append(dict(idx=int(t[0]), kind=t[1], p1=t[2], p2=t[3], base=int(t[4]),
                          b=int(t[5]), n=int(t[6]), ncl=int(t[7]),
                          lits=[int(x) for x in t[8].split()]))
    return specs


def load_blocks(d):
    return {k: int(v) for k, v in (l.split() for l in open(f"{d}/blocks.txt"))}


def main():
    cnf, core, d = sys.argv[1], sys.argv[2], sys.argv[3]
    out = sys.argv[5] if len(sys.argv) > 5 and sys.argv[4] == "--json" else None
    far, specs, blocks = load_far(d), load_specs(d), load_blocks(d)

    def V(y):
        p, q, _ = far[y]
        return f"{y}{{{p},{q}}}"

    def var(v):
        if v < 7057:
            return f"x({V((v - 1) // 84)},{V((v - 1) % 84)})"
        if v < 599761:
            r = v - 7057
            return f"a({V(r // 7056)},{V(r % 84)},{V((r % 7056) // 84)})"
        for s in specs:
            if s["base"] <= v < s["base"] + (s["n"] - 1) * s["b"]:
                i, j = (v - s["base"]) // s["b"] + 1, (v - s["base"]) % s["b"] + 1
                return f"s[{s['idx']}]({i},{j})"
        return f"v{v}"

    def lit(l):
        return ("-" if l < 0 else "") + var(abs(l))

    keys = []
    for line in open(core):
        if line.startswith(("p", "c")) or not line.strip():
            continue
        keys.append(tuple(sorted(int(x) for x in line.split()[:-1])))
    want = set(keys)
    where, occ = {}, defaultdict(list)
    with open(cnf) as f:
        header = f.readline().split()
        total = int(header[3])
        for i, line in enumerate(f):
            k = tuple(sorted(int(x) for x in line.split()[:-1]))
            if k in want:
                occ[k].append(i)
                where.setdefault(k, i)
    missing = [k for k in keys if k not in where]

    a_end = blocks["and"]
    f_end = a_end + blocks["flip"]
    u_end = f_end + blocks["unit"]
    starts, s0 = [], u_end
    for s in specs:
        starts.append(s0)
        s0 += s["ncl"]
    base_end = s0

    def origin(i):
        if i < a_end:
            return "and", None
        if i < f_end:
            return "flip", None
        if i < u_end:
            return "unit", None
        if i < base_end:
            lo, hi = 0, len(specs) - 1
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if starts[mid] <= i:
                    lo = mid
                else:
                    hi = mid - 1
            return "spec", lo
        if i < base_end + 2:
            return "subcase_unit", None
        return "cube_unit", None

    kinds = Counter()
    by_spec = defaultdict(list)
    rows = []
    for k in keys:
        if k not in where:
            continue
        o, s = origin(where[k])
        kinds[o if o != "spec" else "spec:" + specs[s]["kind"]] += 1
        txt = " ".join(lit(l) for l in k)
        if o == "spec":
            by_spec[s].append(txt)
        rows.append(dict(index=where[k], origin=o, spec=s, clause=list(k), text=txt))

    print(f"cnf header clauses={total}  base blocks: and<{a_end} flip<{f_end} unit<{u_end} "
          f"counters<{base_end}  extra={total - base_end}")
    print(f"core clauses={len(keys)} located={len(keys) - len(missing)} missing={len(missing)}")
    print("origin counts:", dict(kinds))
    for k, ix in occ.items():
        if len(ix) > 1:
            print(f"repeated in CNF (origin taken from first index): {' '.join(lit(l) for l in k)} "
                  f"at {ix} -> {[origin(i)[0] for i in ix]}")
    groups = defaultdict(set)
    for r in rows:
        if r["origin"] == "and":
            (a,) = [abs(l) for l in r["clause"] if abs(l) >= 7057]
            t = a - 7057
            groups[(t // 7056, (t % 7056) // 84)].add(t % 84)
    for (i, j), ks in sorted(groups.items()):
        sel = f"k = {sorted(ks)}" if len(ks) <= 42 else f"all k except {sorted(set(range(84)) - ks)}"
        print(f"and-clauses on a({i},k,{j}): {len(ks)} values of k, {sel}")
    for o in ("unit", "subcase_unit", "cube_unit", "flip", "and"):
        sel = [r for r in rows if r["origin"] == o]
        if sel:
            print(f"--- {o} ({len(sel)})")
            for r in sel:
                print(f"  [{r['index']}] {r['text']}")
    print(f"--- counter blocks used ({len(by_spec)})")
    for s in sorted(by_spec):
        sp = specs[s]
        lab = {"deg": f"deg {V(int(sp['p1']))}",
               "K": f"K {V(int(sp['p1']))},{V(int(sp['p2']))}",
               "NF": f"NF a={sp['p1']} j={V(int(sp['p2']))}"}[sp["kind"]]
        print(f"  spec {s}: {lab}  sum={sp['b']} over {sp['n']} lits  ({len(by_spec[s])} core clauses)")
    if out:
        json.dump(dict(rows=rows, missing=[list(k) for k in missing],
                       specs_used={s: specs[s]["kind"] + " " + specs[s]["p1"] + " " + specs[s]["p2"]
                                   for s in by_spec}), open(out, "w"), indent=1)


if __name__ == "__main__":
    main()
