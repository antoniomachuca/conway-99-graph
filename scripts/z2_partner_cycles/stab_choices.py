"""[helpers copied from stab_obstruction.py]
Prompt 45 obstruction screen O4 (EXPLORED): does Stab(a) forbid an invariant PC2 witness?

For each Gamma3 / Gamma4 involution: enumerate Stab_Aut(G)(a) as the line-preserving
permutations of the 2m points of N(a) whose induced map on far vertices preserves X
(backtracking, method 1), then verify every element as a full permutation of V(G) against the
rebuilt adjacency A and check that it commutes with t and that the set is closed under
composition (method 2). For each non-loop cycle (orbits seq[0], seq[1] = M seq[0],
seq[2] = P seq[1], ...) and each g mapping the cycle to itself, compute s(g) = v(g o)/v(o) for
the alternating witness v(seq[i]) = (-1)^ceil(i/2) and assert that s(g) is constant on the
cycle. A cycle with some s(g) = -1 has no Stab(a)-invariant witness.
"""
import json
import pickle
import sys
from collections import Counter, defaultdict

import numpy as np

PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"
OUT = "/Users/antoniomachuca/conway_scratch/partner_cycles_p45/stab_obstruction.json"


def rebuild(e):
    m = int(e["m"]); k = 2 * m
    NE = [tuple(int(v) for v in pq) for pq in e["NE"]]
    nf = len(NE); n = 1 + k + nf
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(k):
        A[0, 1 + i] = A[1 + i, 0] = 1
    for l in range(m):
        A[1 + 2 * l, 2 + 2 * l] = A[2 + 2 * l, 1 + 2 * l] = 1
    for j, (p, q) in enumerate(NE):
        for x in (p, q):
            A[1 + x, 1 + k + j] = A[1 + k + j, 1 + x] = 1
    X = np.asarray(e["X"], dtype=np.int64)
    A[1 + k:, 1 + k:] = X
    assert (A @ A + A - (k - 2) * np.eye(n, dtype=np.int64) == 2).all()
    flip = [int(v) for v in e["flip"]]
    T = np.array([0] + [1 + (i ^ 1) for i in range(k)] + [1 + k + flip[j] for j in range(nf)])
    assert (A[np.ix_(T, T)] == A).all() and [v for v in range(n) if T[v] == v] == [0]
    return m, k, NE, nf, n, A, X, T, flip


def stab_points(m, NE, X):
    fidx = {frozenset(pq): j for j, pq in enumerate(NE)}
    newf = []  # far vertices completed when line i is assigned
    for i in range(m):
        newf.append([j for j, (p, q) in enumerate(NE) if max(p // 2, q // 2) == i])
    Xl = X.tolist()
    sols = []
    g = [None] * (2 * m)
    used = [False] * m
    done = []

    def img(j):
        p, q = NE[j]
        return fidx[frozenset((g[p], g[q]))]

    def rec(i):
        if i == m:
            sols.append(tuple(g))
            return
        for tl in range(m):
            if used[tl]:
                continue
            for sgn in (0, 1):
                g[2 * i], g[2 * i + 1] = 2 * tl + sgn, 2 * tl + (1 - sgn)
                used[tl] = True
                new = newf[i]
                ok = True
                im = {j: img(j) for j in new}
                for j in new:
                    gj = im[j]
                    row, grow = Xl[j], Xl[gj]
                    for (j2, gj2) in done:
                        if row[j2] != grow[gj2]:
                            ok = False; break
                    if not ok:
                        break
                    for j2 in new:
                        if row[j2] != grow[im[j2]]:
                            ok = False; break
                    if not ok:
                        break
                if ok:
                    done.extend(im.items())
                    rec(i + 1)
                    del done[len(done) - len(new):]
                used[tl] = False
                g[2 * i] = g[2 * i + 1] = None
    rec(0)
    return sols, fidx



OUT2 = "/Users/antoniomachuca/conway_scratch/partner_cycles_p45/stab_choices.json"


def main():
    """O3: can a Stab(a)-invariant rule pick one connection per step of a control cycle?
    Partner step o' -> Po': g with g o' = o', g Po' = Po' swapping the two apex orbits (kind 0)
    or the two apexes (kind 1: point vs far, never swapped).  Mate step o -> Mo: g with g o = o
    swapping the two lines of base(o)."""
    data = pickle.load(open(PKL, "rb"))
    summary = Counter()
    for idx, e in enumerate(data):
        if e["graph"] not in ("Gamma3", "Gamma4"):
            continue
        m, k, NE, nf, n, A, X, T, flip = rebuild(e)
        sols, fidx = stab_points(m, NE, X)
        perms = []
        for gp in sols:
            P = np.array([0] + [1 + gp[i] for i in range(k)] +
                         [1 + k + fidx[frozenset((gp[p], gp[q]))] for (p, q) in NE])
            assert (A[np.ix_(P, P)] == A).all() and (P[T] == T[P]).all()
            perms.append((gp, P))
        orb, reps = {}, []
        for j in range(nf):
            if j not in orb:
                orb[j] = orb[flip[j]] = len(reps); reps.append(j)
        no = len(reps)
        base = [frozenset((NE[r][0] // 2, NE[r][1] // 2)) for r in reps]
        partner = []
        for y in reps:
            com = [int(c) for c in np.nonzero(A[1 + k + y] & A[1 + k + flip[y]])[0]]
            partner.append(orb[com[0] - 1 - k])
        byb = defaultdict(list)
        for o in range(no):
            byb[base[o]].append(o)
        mate = [None] * no
        for o1, o2 in byb.values():
            mate[o1], mate[o2] = o2, o1
        gorb = [[orb[int(P[1 + k + reps[o]]) - 1 - k] for o in range(no)] for _, P in perms]
        glines = [[gp[2 * l] // 2 for l in range(m)] for gp, _ in perms]

        def apexes(o):
            u = 1 + k + reps[o]
            zz = [int(x) for x in np.nonzero(A[u])[0] if x > k and orb[int(x) - 1 - k] == partner[o]]
            assert len(zz) == 2
            out = []
            for z in zz:
                c = [int(x) for x in np.nonzero(A[u] & A[z])[0]]
                assert len(c) == 1
                out.append(("pt", (c[0] - 1) // 2) if c[0] <= k else ("far", orb[c[0] - 1 - k]))
            return out
        seen = set()
        for o0 in range(no):
            if o0 in seen or partner[o0] == mate[o0]:
                continue
            seq, o = [], o0
            while True:
                seq += [o, mate[o]]
                o = partner[mate[o]]
                if o == o0:
                    break
            seen.update(seq)
            L = len(seq) // 2
            for i in range(L):
                oi, oo = seq[2 * i], seq[2 * i + 1]
                # mate step oi -> oo
                e1, e2 = sorted(base[oi])
                sw = any(go[oi] == oi and gl[e1] == e2 and gl[e2] == e1 for go, gl in zip(gorb, glines))
                summary[(e["graph"], L, "mate", "swap" if sw else "no swap")] += 1
                # partner step oo -> P oo
                po = partner[oo]
                ap = apexes(oo)
                kind = len(base[oo] & base[po])
                if ap[0][0] != ap[1][0]:
                    summary[(e["graph"], L, "partner kind %d" % kind, "point vs far")] += 1
                    continue
                w1, w2 = ap[0][1], ap[1][1]
                sw = any(go[oo] == oo and go[po] == po and go[w1] == w2 and go[w2] == w1 for go in gorb)
                summary[(e["graph"], L, "partner kind %d" % kind, "swap" if sw else "no swap")] += 1
    out = [{"key": list(kk), "count": v} for kk, v in sorted(summary.items())]
    json.dump(out, open(OUT2, "w"), indent=1)
    print("(graph, cycle length, step, Stab(a) swaps the two connections?): count")
    for kk, v in sorted(summary.items()):
        print(kk, v)
    return 0


if __name__ == "__main__":
    sys.exit(main())
