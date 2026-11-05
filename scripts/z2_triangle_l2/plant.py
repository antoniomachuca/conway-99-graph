"""Plant a triangle of a real srg(n, k, 1, 2) into TriangleEnc and check the CNF accepts it.

Usage: plant.py <edges file | paley9> <level> <ntriangles> [seed]
For each sampled triangle, the free variables are fixed to the graph's values and a
SAT call (CaDiCaL via pysat, assumptions) must return SAT.  Also reports delta and
whether --delta0 clauses would be violated (they must be violated iff delta >= 1).
"""
import random
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from encode import TriangleEnc  # noqa: E402


def load(path):
    if path == "paley9":
        V = [(i, j) for i in range(3) for j in range(3)]
        adj = {v: set() for v in range(9)}
        for a in range(9):
            for b in range(9):
                if a != b and (V[a][0] == V[b][0] or V[a][1] == V[b][1]):
                    adj[a].add(b)
        return adj
    adj = {}
    for line in open(path):
        a, b = map(int, line.split())
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    return adj


def triangles(adj):
    out = []
    for a in adj:
        for b in adj[a]:
            if b > a:
                for c in adj[a] & adj[b]:
                    if c > b:
                        out.append((a, b, c))
    return out


def label(adj, A, B, C):
    D = {A, B, C}
    XA = sorted(adj[A] - D)
    used, order = set(), []
    for p in XA:
        if p in used:
            continue
        q = [x for x in adj[p] & set(XA)]
        assert len(q) == 1
        order += [p, q[0]]
        used |= {p, q[0]}
    a = {z: order[z] for z in range(len(order))}
    XB, XC = adj[B] - D, adj[C] - D
    b = {z: (adj[a[z]] & XB).pop() for z in a}
    c = {z: (adj[a[z]] & XC).pop() for z in a}
    ainv = {v: z for z, v in a.items()}
    W = [v for v in adj if v not in D and not (adj[v] & D)]
    walpha = {}
    for w in W:
        zs = sorted(ainv[x] for x in adj[w] & set(XA))
        assert len(zs) == 2
        walpha[tuple(zs)] = w
    return a, b, c, walpha


def assignment(enc, adj, a, b, c, walpha):
    w = [walpha[al] for al in enc.alphas]
    lits = []
    for key, vid in enc.free_vars().items():
        t = key[0]
        if t == "TB":
            val = b[key[2]] in adj[b[key[1]]]
        elif t == "TC":
            val = c[key[2]] in adj[c[key[1]]]
        elif t == "S":
            val = c[key[2]] in adj[b[key[1]]]
        elif t == "EB":
            val = b[key[2]] in adj[w[key[1]]]
        elif t == "EC":
            val = c[key[2]] in adj[w[key[1]]]
        elif t == "AW":
            val = w[key[2]] in adj[w[key[1]]]
        lits.append(vid if val else -vid)
    return lits


def delta(adj, A, B, C):
    """grids through the triangle: tau_A edges {p,p'} whose images are a parallel line pair."""
    D = {A, B, C}
    XA = adj[A] - D
    cnt = 0
    for p in XA:
        pp = (adj[p] & XA).pop()
        if pp < p:
            continue
        q, r = (adj[p] & adj[B] - D).pop(), (adj[p] & adj[C] - D).pop()
        q2, r2 = (adj[pp] & adj[B] - D).pop(), (adj[pp] & adj[C] - D).pop()
        if r in adj[q] and r2 in adj[q2] and q2 in adj[q] and r2 in adj[r]:
            cnt += 1
    return cnt


def main():
    from pysat.solvers import Solver
    path, level, ntri = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    adj = load(path)
    n = len(adj)
    k = len(adj[0])
    enc = TriangleEnc(k, level).build()
    nfree = len(enc.free_vars())
    print(f"graph={path} n={n} k={k} level={level} nv={enc.pool.top} clauses={len(enc.cnf.clauses)} free={nfree}")
    tris = triangles(adj)
    random.Random(seed).shuffle(tris)
    ok = 0
    with Solver(name="cadical195", bootstrap_with=enc.cnf.clauses) as s:
        for (A, B, C) in tris[:ntri]:
            a, b, c, walpha = label(adj, A, B, C)
            lits = assignment(enc, adj, a, b, c, walpha)
            sat = s.solve(assumptions=lits)
            d = delta(adj, A, B, C)
            val = {abs(l): l > 0 for l in lits}
            viol = 0
            for i in range(enc.Z // 2):
                if all(val[abs(l)] == (l > 0) for l in enc.grid_lits(i)):
                    viol += 1
            print(f"tri={(A, B, C)} sat={sat} delta={d} grid_edges_in_encoding={viol}")
            ok += bool(sat) and (viol == d)
    print(f"accepted {ok}/{min(ntri, len(tris))}")


if __name__ == "__main__":
    main()
