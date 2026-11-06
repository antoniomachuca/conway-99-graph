"""Prompt 45 obstruction screen O4 (EXPLORED): does Stab(a) forbid an invariant PC2 witness?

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


def main():
    data = pickle.load(open(PKL, "rb"))
    out = []
    summary = Counter()
    for idx, e in enumerate(data):
        if e["graph"] not in ("Gamma3", "Gamma4"):
            continue
        m, k, NE, nf, n, A, X, T, flip = rebuild(e)
        sols, fidx = stab_points(m, NE, X)
        # method 2: full permutations, verified against A, commuting with T, closed
        perms = []
        for gp in sols:
            P = [0] + [1 + gp[i] for i in range(k)] + \
                [1 + k + fidx[frozenset((gp[p], gp[q]))] for (p, q) in NE]
            P = np.array(P)
            assert sorted(P.tolist()) == list(range(n))
            assert (A[np.ix_(P, P)] == A).all(), "not an automorphism"
            assert (P[T] == T[P]).all(), "does not commute with t"
            perms.append(P)
        pset = {tuple(P.tolist()) for P in perms}
        for P1 in perms[: min(len(perms), 40)]:
            for P2 in perms[: min(len(perms), 40)]:
                assert tuple(P1[P2].tolist()) in pset, "not closed"
        # orbits and cycles
        orb = {}
        reps = []
        for j in range(nf):
            if j not in orb:
                orb[j] = orb[flip[j]] = len(reps); reps.append(j)
        no = len(reps)
        base = [frozenset((NE[r][0] // 2, NE[r][1] // 2)) for r in reps]
        partner = []
        for o, y in enumerate(reps):
            com = [int(c) for c in np.nonzero(A[1 + k + y] & A[1 + k + flip[y]])[0]]
            partner.append(orb[com[0] - 1 - k])
        byb = defaultdict(list)
        for o in range(no):
            byb[base[o]].append(o)
        mate = [None] * no
        for o1, o2 in byb.values():
            mate[o1], mate[o2] = o2, o1
        seen = set(); cycles = []
        for o0 in range(no):
            if o0 in seen or partner[o0] == mate[o0]:
                continue
            seq, o = [], o0
            while True:
                seq += [o, mate[o]]
                o = partner[mate[o]]
                if o == o0:
                    break
            seen.update(seq); cycles.append(seq)
        gorb = [[orb[int(P[1 + k + reps[o]]) - 1 - k] for o in range(no)] for P in perms]
        rec = {"inv": idx, "graph": e["graph"], "stab_order": len(perms), "cycles": []}
        for seq in cycles:
            L2 = len(seq)
            v = {seq[i]: (-1) ** ((i + 1) // 2) for i in range(L2)}
            ok_alt = all(v[seq[i]] != v[seq[(i + 1) % L2]] if i % 2 == 0 else
                         v[seq[i]] == v[seq[(i + 1) % L2]] for i in range(L2))
            svals = Counter()
            for go in gorb:
                if go[seq[0]] not in v:
                    continue
                if not all(go[o] in v for o in seq):
                    continue
                s = v[go[seq[0]]] * v[seq[0]]
                assert all(v[go[o]] * v[o] == s for o in seq), "s not constant"
                svals[s] += 1
            rec["cycles"].append({"len": L2 // 2, "alt_ok": ok_alt,
                                  "stabilizers": svals[1] + svals[-1], "s_minus": svals[-1]})
            summary[(e["graph"], len(perms), L2 // 2, ok_alt, svals[-1] > 0)] += 1
        out.append(rec)
    json.dump(out, open(OUT, "w"), indent=0)
    print("(graph, |Stab(a)|, cycle length, alternating v consistent, some g with s = -1): count")
    for key, c in sorted(summary.items()):
        print(key, c)
    return 0


if __name__ == "__main__":
    sys.exit(main())
