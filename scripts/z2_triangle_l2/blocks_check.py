"""Check, on control graphs, the t-free block counts at a triangle D (note 57 section 1):
blocks = components of the 3(k-2)/2 lines through the vertices of D other than D, two lines
joined when they are disjoint with an edge besides the D-edge (M > 0).  Each block has s lines
per vertex of D; delta(D) = #blocks with s = 1.  For every far vertex w, n_C(w) = #neighbours on
the block's lines; predicted: sum_w n_C = 6s(k-4), sum_w n_C^2 = 6s(k-4) + 60s^2 - 60s.
Usage: blocks_check.py <edges> <ntri> <seed>"""
import random, sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from plant import load, triangles, delta

adj = load(sys.argv[1]); k = len(adj[0])
tris = triangles(adj); random.Random(int(sys.argv[3])).shuffle(tris)
bad = 0; hist = {}
for (A, B, C) in tris[:int(sys.argv[2])]:
    D = {A, B, C}
    lines = []
    for p in (A, B, C):
        X = adj[p] - D
        for x in X:
            y = (adj[x] & X).pop()
            if x < y:
                lines.append((p, frozenset((x, y))))
    par = list(range(len(lines)))
    def f(i):
        while par[i] != i: par[i] = par[par[i]]; i = par[i]
        return i
    for i, (p, e) in enumerate(lines):
        for j, (q, g) in enumerate(lines):
            if p < q and any(y in adj[x] for x in e for y in g):
                par[f(i)] = f(j)
    comps = {}
    for i in range(len(lines)): comps.setdefault(f(i), []).append(i)
    W = [v for v in adj if v not in D and not (adj[v] & D)]
    svals = []
    for c in comps.values():
        per = {p: sum(1 for i in c if lines[i][0] == p) for p in (A, B, C)}
        s = per[A]
        assert per[B] == s and per[C] == s, per
        pts = set().union(*(lines[i][1] for i in c))
        n = [len(adj[w] & pts) for w in W]
        ok = sum(n) == 6 * s * (k - 4) and sum(x * x for x in n) == 6 * s * (k - 4) + 60 * s * s - 60 * s
        bad += not ok
        svals.append(s)
    d = delta(adj, A, B, C)
    assert d == svals.count(1), (d, svals)
    key = tuple(sorted(svals)); hist[key] = hist.get(key, 0) + 1
print(sys.argv[1].split('/')[-1], "k", k, "triangles", sum(hist.values()), "failures", bad, "patterns", hist)
