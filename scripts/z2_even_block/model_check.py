"""Decode a Kissat model of a local_cnf.py system and test it against what was not encoded.

  python3 -I model_check.py STEM

Reads STEM.model and STEM.tags.json, rebuilds the far-far matrix X and reports:
  K          the kind-2 pairs of the model and the K-degrees;
  orient     at every edge e (anchor point 2e): O_e, I_e, the blocks and the pattern;
  PT, DEG    point-far rows and degrees (encoded rows must hold);
  LM         far-far lambda/mu over all pairs, split by where the pair lies (the pairs that
             were not encoded are the test);
  G3         the grid rows at every kind-2 pair of the model (k = 14 form).
EXPLORED tool.
"""
import collections
import itertools
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from local_cnf import Builder  # noqa: E402


def load_model(stem):
    true = set()
    with open(stem + ".model") as fh:
        for line in fh:
            true.update(int(x) for x in line.split()[1:] if int(x) > 0)
    return true


def matrix(B, true):
    X = np.zeros((B.n, B.n), dtype=np.int8)
    for (v, w), var in B.xv.items():
        X[v, w] = X[w, v] = var in true
    return X


def blocks(B, X, e):
    p, q = 2 * e, 2 * e + 1
    others = [g for g in range(B.m) if g != e]
    adj = {g: set() for g in others}
    for g, h in itertools.permutations(others, 2):
        for x in (2 * g, 2 * g + 1):
            for y in (2 * h, 2 * h + 1):
                if X[B.F(p, x), B.F(p, y)] or X[B.F(p, x), B.F(q, y)]:
                    adj[g].add(h)
    seen, comps = set(), []
    for g in others:
        if g in seen:
            continue
        stack, comp = [g], set()
        while stack:
            u = stack.pop()
            if u not in comp:
                comp.add(u)
                stack.extend(adj[u] - comp)
        seen |= comp
        comps.append(sorted(comp))
    return comps


def main():
    stem = sys.argv[1]
    meta = json.load(open(stem + ".tags.json"))["meta"]
    B = Builder(meta["m"])
    X = matrix(B, load_model(stem))
    m, n = B.m, B.n
    a = lambda i, j: int(X[B.F(2 * i, 2 * j), B.F(2 * i, 2 * j + 1)])
    K = [(i, j) for i, j in itertools.combinations(range(m), 2) if a(i, j) and a(j, i)]
    deg = collections.Counter(x for p in K for x in p)
    print("K", K, "degrees", dict(sorted(deg.items())))
    for e in range(m):
        O = [s for s in range(m) if s != e and a(e, s)]
        I = [s for s in range(m) if s != e and a(s, e)]
        comps = blocks(B, X, e)
        print(f"edge {e}: O={O} I={I} blocks={comps} pattern={sorted(map(len, comps), reverse=True)}")
    pts = [set(f) for f in B.far]
    bad = collections.Counter()
    for z in range(2 * m):
        for v in range(n):
            d = 2 - (z in pts[v]) - ((z ^ 1) in pts[v])
            if sum(X[w, v] for w in B.star[z] if w != v) != d:
                bad["PT"] += 1
    bad["DEG"] = int(np.sum(X.sum(axis=1) != B.k - 2))
    star = lambda e: set(B.edge_star(e))
    enc = collections.Counter()
    C = X.astype(int) @ X.astype(int)
    S0, S1 = star(0), star(1)
    for v, w in itertools.combinations(range(n), 2):
        c = len(pts[v] & pts[w])
        ok = C[v, w] + X[v, w] == 2 - c
        where = ("in S0" if v in S0 and w in S0 else "in S1" if v in S1 and w in S1
                 else "S0xS1" if (v in S0 and w in S1) or (v in S1 and w in S0)
                 else "touch" if v in S0 | S1 or w in S0 | S1 else "far")
        enc[(where, ok)] += 1
    print("PT/DEG violations", dict(bad))
    print("lambda/mu by location (ok, fail):",
          {k: (enc[(k, True)], enc[(k, False)]) for k in ("in S0", "in S1", "S0xS1", "touch", "far")})
    for i, j in K:
        cells = B.cells(i, j)
        E = {2 * i, 2 * i + 1, 2 * j, 2 * j + 1}
        h = collections.Counter(int(sum(X[v, c] for c in cells)) for v in range(n)
                                if not (pts[v] & E))
        print(f"grid {i}{j}: cells seen by far vertices avoiding E_i, E_j: {dict(sorted(h.items()))}")


if __name__ == "__main__":
    main()
