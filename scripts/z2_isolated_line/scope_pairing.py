#!/usr/bin/env python3
"""Prompt 41, lead 2.4 (candidate C4), filter step 4: the partner bookkeeping on r00-r07.

m = 7 lines, 21 bases {e, s}, two t-orbits per base (42). For each open K-type of note 47
the script builds a fixed-point-free involution pi of the orbits with
  K-base: its two orbits are partners (K-case);
  other base: partner on a base disjoint from it (case 3),
so f_e = g_e = 0 at every line. Method 1: augmenting paths on the bipartite double cover
(copy 0 of a base -> copy 1 of a disjoint non-K base), bases in increasing order. Method 2:
backtracking on the orbits themselves, the last unpaired orbit first, partners from the end.
Each pi is checked from scratch: involution, no fixed point, K-pairs, disjoint bases off K,
and the per-line counts recomputed by classifying the partner base as in partner_screen.py
method 1, with (P3) 2 kappa_e K-case orbits, (P5) sum_e c3(e) = 4 D and sum_e g_e = 2 sum_e f_e,
D = #pairs with disjoint bases = 21 - |K| - sum f, and 12 = 2 kappa + 2 f + g + c3 per line.
Second part: the K = empty star classes (kempty_classes.json) with Fix = empty, i.e. f_e = 0
at an isolated line, counted from the stored field and from (mu, nu) recomputed.

Usage: python3 -I scope_pairing.py CLASSES.json SIGMA1.jsonl SIGMA2.jsonl
"""
import collections
import itertools
import json
import sys
import time

M = 7
BASES = [frozenset(b) for b in itertools.combinations(range(M), 2)]
TYPES = {
    "r00 K=empty": [],
    "r01 P2": [(0, 1)],
    "r02 P3": [(0, 1), (1, 2)],
    "r03 2P2": [(0, 1), (2, 3)],
    "r04 C3": [(0, 1), (1, 2), (0, 2)],
    "r05 P4": [(0, 1), (1, 2), (2, 3)],
    "r06 P2+P3": [(0, 1), (2, 3), (3, 4)],
    "r07 3P2": [(0, 1), (2, 3), (4, 5)],
}


def method1(K):
    free = [b for b in BASES if b not in K]
    match = {}            # copy-1 base -> copy-0 base

    def augment(b, seen):
        for c in free:
            if c & b or c in seen:
                continue
            seen.add(c)
            if c not in match or augment(match[c], seen):
                match[c] = b
                return True
        return False

    for b in free:
        if not augment(b, set()):
            return None
    pi = {}
    for c, b in match.items():
        pi[(b, 0)] = (c, 1)
        pi[(c, 1)] = (b, 0)
    for b in K:
        pi[(b, 0)], pi[(b, 1)] = (b, 1), (b, 0)
    return pi


def method2(K):
    orbs = [(b, i) for b in BASES for i in (0, 1)]
    pi = {}
    for b in K:
        pi[(b, 0)], pi[(b, 1)] = (b, 1), (b, 0)

    def dfs():
        left = [o for o in orbs if o not in pi]
        if not left:
            return True
        o = left[-1]
        for q in reversed(left[:-1]):
            if q[0] & o[0]:
                continue
            pi[o], pi[q] = q, o
            if dfs():
                return True
            del pi[o], pi[q]
        return False

    return pi if dfs() else None


def check(pi, K):
    fails = collections.Counter()
    for o, q in pi.items():
        if q == o or pi.get(q) != o:
            fails["involution"] += 1
        if o[0] in K and q[0] != o[0]:
            fails["K_pair"] += 1
        if o[0] not in K and o[0] & q[0]:
            fails["disjoint"] += 1
    if len(pi) != 42:
        fails["size"] += 1
    kdeg = collections.Counter(v for b in K for v in b)
    lines = []
    for e in range(M):
        k2 = via = g = c3 = 0
        for s in range(M):
            if s == e:
                continue
            b1 = frozenset((e, s))
            for i in (0, 1):
                b2 = pi[(b1, i)][0]
                if b2 == b1:
                    k2 += 1
                elif e in b2:
                    via += 1
                elif s in b2:
                    g += 1
                else:
                    c3 += 1
        if k2 != 2 * kdeg[e]:
            fails["P3"] += 1
        if 2 * (M - 1) != k2 + via + g + c3:
            fails["line_total"] += 1
        lines.append((k2 // 2, via // 2, g, c3))
    # frozensets compare by inclusion, so a pair is read back as a tuple, not by min/max
    pairs = [tuple(pr) for pr in {frozenset((o, q)) for o, q in pi.items()}]
    D = sum(1 for (o, q) in pairs if not (o[0] & q[0]))
    if len(pairs) != 21:
        fails["pairs"] += 1
    if sum(t[3] for t in lines) != 4 * D:
        fails["P5_c3"] += 1
    if sum(t[2] for t in lines) != 2 * sum(t[1] for t in lines):
        fails["P5_g"] += 1
    if D != 21 - len(K) - sum(t[1] for t in lines):
        fails["D_formula"] += 1
    return fails, lines, D


def main():
    for name, edges in TYPES.items():
        K = {frozenset(b) for b in edges}
        out = []
        for meth in (method1, method2):
            t = time.time()
            pi = meth(K)
            print(f"    {meth.__name__}: {time.time() - t:.2f} s", flush=True)
            if pi is None:
                out.append(("no pi", None, None))
                continue
            fails, lines, D = check(pi, K)
            out.append((dict(fails), tuple(lines), D))
        iso = [e for e in range(M) if all(e not in b for b in K)]
        agree = out[0][1:] == out[1][1:]
        print(f"{name:12s} |K|={len(K)} isolated={len(iso)} m1 fails={out[0][0]} m2 fails={out[1][0]} "
              f"D={out[0][2]}/{out[1][2]} lines agree={agree}")
        print("    (kappa,f,g,c3) per line:", out[0][1])
    classes = json.load(open(sys.argv[1]))
    allowed = ([6], [4, 2], [2, 2, 2])
    ctr = collections.Counter()
    for r in classes:
        mu, nu = r["mu"], r["nu"]
        fix_re = sum(1 for x in range(12) if mu[x] == nu[x])
        fix_st = r["fix"] if isinstance(r["fix"], int) else len(r["fix"])
        ok = r["pattern"] in allowed and r["Nmin"] >= 0
        ctr[(fix_st == fix_re, ok, fix_re)] += 1
    print("K=empty classes: (stored fix == recomputed, pattern law and N>=0, |Fix|) -> count")
    for k_, v in sorted(ctr.items()):
        print("   ", k_, v)
    sig = {}
    for path in sys.argv[2:4]:
        for line in open(path):
            row = json.loads(line)
            if row.get("verdict") == "sigma":
                sig.setdefault(row["id"], set()).add(row["order"])
    byid = {r["id"]: r for r in classes}
    print("classes with a verified sigma (C3a), with |Fix| and the orders that found it:")
    for i in sorted(sig):
        r = byid[i]
        fix_re = sum(1 for x in range(12) if r["mu"][x] == r["nu"][x])
        print(f"    class {i}: pattern {r['pattern']} |Fix| = {fix_re} orders {sorted(sig[i])}")


if __name__ == "__main__":
    main()
