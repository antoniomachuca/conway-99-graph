"""Prompt 46 lead 1: runs at e on the (5,1) classes (EXPLORED tool, 2026-11-06).

  python3 -I -B class_runs.py [CLASS_TABLE.jsonl]

A run at e is a maximal tau-mu path x0 -mu- y1 -tau- x1 -mu- ... inside the free Fix (mu = nu
there); its first and last bases are the half-Fix lines it touches.  Method 1 walks the paths.
Method 2 counts without paths: D_e = 2 * #open runs and f_e = sum of run lengths, where a run of
length r covers r + 1 lines (closed runs: r lines).  Also checks on the class data that every
line carrying a Fix point is labelled Z (hand fact 1 of prompt 46 section 3).
"""
import json
import sys
from collections import Counter

IN = sys.argv[1] if len(sys.argv) > 1 else "/Users/antoniomachuca/conway_scratch/even_block_p46/class_table.jsonl"


def runs(mu, fix):
    """Return (open run lengths, closed run lengths) by walking tau-mu paths in Fix."""
    seen, opn, cls = set(), [], []
    for x0 in sorted(fix):
        if x0 in seen:
            continue
        # walk back to an end: a point z in Fix with z' not in Fix, along x -> mu x -> (mu x)'
        z, steps = x0, 0
        while (z ^ 1) in fix and steps < 20:
            z = mu[z ^ 1]
            steps += 1
        closed = steps >= 20 or (z ^ 1) in fix
        if closed:
            cyc, z = [], x0
            while True:
                seen.update({z, mu[z]})
                cyc.append(z)
                z = mu[z] ^ 1
                if z == x0:
                    break
            cls.append(len(cyc))
            continue
        # from the end z (z' not in Fix) walk forward
        length, y = 0, z
        while True:
            seen.update({y, mu[y]})
            length += 1
            w = mu[y]
            if (w ^ 1) not in fix:
                break
            y = w ^ 1
        opn.append(length)
    return opn, cls


def main():
    R = [json.loads(line) for line in open(IN)]
    cnt = Counter()
    bad_label = bad_count = 0
    for r in R:
        if r["twisted"]:
            continue
        mu, fix = r["mu"], set(r["fix"])
        assert all(mu[x] == r["nu"][x] for x in fix)
        for x in fix:
            if r["labels"][x // 2] != "Z":
                bad_label += 1
        opn, cls = runs(mu, fix)
        if 2 * len(opn) != r["D"] or sum(opn) + sum(cls) != r["f"]:
            bad_count += 1
        lines_cov = sum(o + 1 for o in opn) + sum(cls)
        cnt[(r["f"], r["D"], tuple(sorted(opn)), tuple(sorted(cls)), lines_cov)] += 1
    print(f"untwisted classes {sum(cnt.values())}")
    print(f"Fix points on a line not labelled Z: {bad_label}")
    print(f"classes where D = 2 #open runs or f = sum of lengths fails: {bad_count}")
    print("(f, D, open run lengths, closed run lengths, lines covered): classes")
    for k in sorted(cnt):
        print(f"  {k}: {cnt[k]}")


if __name__ == "__main__":
    main()
