#!/usr/bin/env python3
"""Merge the H2 pieces written by h2_composites.py.

  python3 -I -B scripts/z2_letter_matchings/h2_merge.py

Reads OUT/pieces/*.summary.json, checks that each graph is covered by its pieces
exactly once from 0 to n_in_graph (the status is written, not asserted), and writes
OUT/h2_composites.jsonl, OUT/h2_summary.json, OUT/h2_ctype_counter.txt and
OUT/h2_composites.out (at most 60 lines).
"""
import glob
import json
import os
import sys
from collections import Counter

OUT = "/Users/antoniomachuca/conway_scratch/letter_matchings_p47/h2"
PDIR = os.path.join(OUT, "pieces")


def main():
    files = sorted(glob.glob(os.path.join(PDIR, "*.summary.json")))
    pieces = [json.load(open(fn)) for fn in files]
    order = []
    for p in pieces:
        if p["graph"] not in order:
            order.append(p["graph"])
    pieces.sort(key=lambda p: (order.index(p["graph"]), p["start"]))

    coverage = {}
    status = {}
    for g in order:
        ps = [p for p in pieces if p["graph"] == g]
        pos, ok = 0, True
        for p in ps:
            if p["start"] != pos:
                ok = False
            pos = max(pos, p["end"])
        n_in = ps[0]["n_in_graph"]
        status[g] = "complete" if (ok and pos == n_in) else f"INCOMPLETE (covered to {pos} of {n_in}, contiguous={ok})"
        coverage[g] = [[p["start"], p["end"]] for p in ps]

    fail = Counter()
    checks = Counter()
    paired = Counter()
    bases = Counter()
    ctype = Counter()
    signbits = Counter()
    empty = 0
    dis = {"kflag": [], "kappa": [], "ab": [], "assert": [], "record": []}
    for p in pieces:
        for row in p["failures"]:
            fail[tuple(row[:-1])] += row[-1]
        for row in p["checks"]:
            checks[tuple(row[:-1])] += row[-1]
        for row in p["paired"]:
            paired[tuple(row[:-1])] += row[-1]
        for row in p["bases"]:
            bases[tuple(row[:-1])] += row[-1]
        for row in p["ctype"]:
            ctype[tuple(row[:-1])] += row[-1]
        for row in p["signbits"]:
            signbits[tuple(row[:-1])] += row[-1]
        empty += p["empty_PT_skipped"]
        dis["kflag"] += p["kflag_dis"]
        dis["kappa"] += p["kappa_dis"]
        dis["ab"] += p["ab_dis"]
        dis["assert"] += p["assert_fail"]
        dis["record"] += p["rec_fail"]

    with open(os.path.join(OUT, "h2_composites.jsonl"), "w") as out:
        for fn in files:
            jl = fn[: -len(".summary.json")] + ".jsonl"
            with open(jl) as fh:
                for line in fh:
                    out.write(line)

    names = []
    for p in pieces:
        for row in p["paired"]:
            if row[1] not in names:
                names.append(row[1])
    summary = {
        "pieces": [os.path.basename(f) for f in files],
        "coverage": coverage, "status": status,
        "bases_by_graph": {k_[0]: v for k_, v in sorted(bases.items())},
        "empty_PT_skipped": empty,
        "failures": {f"{k_[0]}|{k_[1]}": v for k_, v in sorted(fail.items())},
        "checks": {f"{k_[0]}|{k_[1]}": v for k_, v in sorted(checks.items())},
        "paired": {f"{k_[0]}|{k_[1]}": v for k_, v in sorted(paired.items())},
        "signbits": [list(k_) + [v] for k_, v in sorted(signbits.items())],
        "disagreements": {key: len(val) for key, val in dis.items()},
        "disagreement_detail": dis,
    }
    with open(os.path.join(OUT, "h2_summary.json"), "w") as fh:
        json.dump(summary, fh, indent=1)
    with open(os.path.join(OUT, "h2_ctype_counter.txt"), "w") as fh:
        for k_, v in sorted(ctype.items()):
            fh.write("\t".join(str(x) for x in k_) + f"\t{v}\n")

    lines = ["merged H2 composites (pieces: " + ", ".join(summary["pieces"]) + ")"]
    for g in order:
        lines.append(f"graph {g}: {status[g]}; bases {bases[(g,)]}; ranges {coverage[g]}")
    lines.append(f"empty P_T skipped (m=2): {empty}")
    lines.append("disagreements: " + ", ".join(f"{key}={len(val)}" for key, val in dis.items()))
    bad = [(k_, v) for k_, v in fail.items() if v]
    lines.append("fact failures: " + ("none" if not bad else "; ".join(f"{k_[0]} {k_[1]}={v}" for k_, v in bad)))
    lines.append("paired per graph (bases paired / bases):")
    for g in order:
        lines.append(f"  {g}: " + "; ".join(f"{n} {paired[(g, n)]}/{bases[(g,)]}" for n in names))
    lines.append("sign bits (graph, kE, kF, s(Dp), s(Dq), s(ge), s(sig_pq)): count")
    for k_, v in sorted(signbits.items()):
        lines.append("  " + str(k_) + f": {v}")
    text = "\n".join(lines[:60]) + "\n"
    with open(os.path.join(OUT, "h2_composites.out"), "w") as fh:
        fh.write(text)
    print(text, end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
