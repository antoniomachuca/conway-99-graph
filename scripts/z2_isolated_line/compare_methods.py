#!/usr/bin/env python3
"""Compare the two method outputs of a prompt-41 screen and print the summary tables.

Usage: python3 -I compare_methods.py OUT_M1.json OUT_M2.json [--table farline]
"""
import collections
import json
import sys


def main():
    a = json.load(open(sys.argv[1]))
    b = json.load(open(sys.argv[2]))
    table = sys.argv[4] if len(sys.argv) > 4 and sys.argv[3] == "--table" else None
    same = True
    for key in a:
        if key == "method":
            continue
        if a[key] != b[key]:
            same = False
            print("DISAGREE", key)
    print("methods agree on every field:", same)
    print("fails m1", a["fails"], "m2", b["fails"])
    if table == "farline":
        # pattern rows: [graph, kappa, nVe, [[size, pts], ...]], count
        agg = collections.defaultdict(collections.Counter)
        for (g, kap, nve, pat), cnt in a["pattern"]:
            agg[(g, kap, nve)][tuple(tuple(x) for x in pat)] += cnt
        for (g, kap, nve), ctr in sorted(agg.items()):
            tot = sum(ctr.values())
            conn = sum(v for p, v in ctr.items() if len(p) == 1)
            sizes = collections.Counter()
            arow22 = 0
            for p, v in ctr.items():
                sizes[tuple(s for s, _ in p)] += v
                if all(10 * q == s for s, q in p):
                    arow22 += v
            print(f"{g:7s} kappa={kap:2d} nVe={nve} lines={tot:6d} connected={conn} "
                  f"n_G(a)=|G|/10 on all G: {arow22}")
            for sz, v in sizes.most_common():
                print(f"    sizes {sz}: {v}")
        print("component of p at L_u: (graph, kappa, size, points) -> count")
        for (g, kap, sz, pts), cnt in a["pcomp"]:
            print(f"    {g:7s} kappa={kap:2d} size={sz:2d} points={pts}: {cnt}")


if __name__ == "__main__":
    main()
