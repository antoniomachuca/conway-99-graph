"""Size estimates for the K-type canonical form (no solver).

Edge-pairs c = 0..20 in the order of Conway/Z2NoTwin.lean (e1t, e2t).  A K-graph is a
list of 21 bits.  Relabelling by a vertex transposition t = (x y) acts as
g'[c] = g[tc(t, c)], tc(t, c) = index of {t(e1 c), t(e2 c)} (the convention of the
planned Lean lemma K2 (pull X) c <-> K2 X (tc c)).
"""
import itertools, sys

E1 = [0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,4,4,5]
E2 = [1,2,3,4,5,6,2,3,4,5,6,3,4,5,6,4,5,6,5,6,6]

def pidx(i, j):
    if i > j: i, j = j, i
    return i * (13 - i) // 2 + (j - i - 1)

assert all(pidx(E1[c], E2[c]) == c for c in range(21))

def etr(x, y, e):
    return y if e == x else (x if e == y else e)

def tc(x, y, c):
    return pidx(etr(x, y, E1[c]), etr(x, y, E2[c]))

def apply_t(x, y, g):
    return tuple(g[tc(x, y, c)] for c in range(21))

TRIPLES = [(c1, c2, c3) for i in range(7) for c1 in range(21) for c2 in range(21) for c3 in range(21)
           if i in (E1[c1], E2[c1]) and i in (E1[c2], E2[c2]) and i in (E1[c3], E2[c3]) and c1 < c2 < c3]
assert len(TRIPLES) == 140
TMAX = {c: [t for t in TRIPLES if t[2] == c] for c in range(21)}

def ok_new(pre):
    c = len(pre) - 1
    return all(not (pre[a] and pre[b] and pre[d]) for (a, b, d) in TMAX[c])

nodes = 0
leaves = []
def go(pre):
    global nodes
    nodes += 1
    if len(pre) == 21:
        leaves.append(tuple(pre)); return
    go(pre + [False])
    p = pre + [True]
    if ok_new(p):
        go(p)
    else:
        nodes += 1
go([])
print("tree nodes", nodes, "leaves", len(leaves))

def adj(g):
    a = {v: [] for v in range(7)}
    for c in range(21):
        if g[c]:
            a[E1[c]].append(E2[c]); a[E2[c]].append(E1[c])
    return a

def components(g):
    """Return [(kind, walk)] with kind 0 = cycle, 1 = path; walk = vertices in order."""
    a = adj(g); seen = set(); comps = []
    for v in range(7):
        if v in seen: continue
        # find component
        stack = [v]; comp = set()
        while stack:
            u = stack.pop()
            if u in comp: continue
            comp.add(u); stack.extend(a[u])
        seen |= comp
        ends = sorted(u for u in comp if len(a[u]) < 2)
        start = ends[0] if ends else min(comp)
        walk = [start]; prev = None; cur = start
        while True:
            nxt = [w for w in a[cur] if w != prev and w not in walk]
            if not nxt: break
            prev, cur = cur, min(nxt); walk.append(cur)
        comps.append((0 if not ends else 1, walk))
    return comps

def canon_perm(g):
    comps = components(g)
    comps.sort(key=lambda kw: (kw[0], -len(kw[1])))
    order = [v for _, w in comps for v in w]       # new vertex k <- old vertex order[k]
    key = tuple((k, len(w)) for k, w in comps)
    return order, key

def transpositions(order):
    """t_1..t_m with (t_1 o ... o t_m)(k) = order[k]."""
    rho = list(range(7)); ts = []
    for j in range(7):
        u = rho.index(order[j])
        if u != j:
            ts.append((j, u))
            # rho <- rho o (j u)
            rho[j], rho[u] = rho[u], rho[j]
    return ts

reps = {}
maxts = 0
for g in leaves:
    order, key = canon_perm(g)
    ts = transpositions(order)
    maxts = max(maxts, len(ts))
    h = g
    for (x, y) in ts:
        h = apply_t(x, y, h)
    if key in reps:
        assert reps[key] == h, (g, key)
    else:
        reps[key] = h
print("types", len(reps), "max transpositions", maxts)
# check image of each rep is a standard layout: edges between consecutive vertices in blocks
for key, h in sorted(reps.items()):
    print(sum(h), key, [c for c in range(21) if h[c]])
