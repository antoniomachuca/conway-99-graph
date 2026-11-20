"""Prompt 45 candidate C4a (EXPLORED screen): is some GF(2)-affine combination of intrinsic
orbit counts a PC2 witness v (v(Mo) = v(o) + 1, v(Po) = v(o)) on every control cycle?

Method 1: features from the adjacency rebuilt from NE and X (apexes read off triangles).
Method 2: features from the cached Q and S of q0_ctl.pkl (apex orbits = the orbits w with
R(o, w) = R(w, Po) = 1). The two feature vectors must agree orbit by orbit.

Output: screen_colourings.json (system sizes, ranks, consistency per graph set).
"""
import json
import pickle
import sys
from collections import Counter, defaultdict

import numpy as np

PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"
OUT = "/Users/antoniomachuca/conway_scratch/partner_cycles_p45/screen_colourings.json"


def structure(e):
    """Orbits, bases, partner, mate from the rebuilt adjacency (method 1 core)."""
    m = int(e["m"])
    k = 2 * m
    NE = [tuple(int(v) for v in pq) for pq in e["NE"]]
    nf = len(NE)
    n = 1 + k + nf
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(k):
        A[0, 1 + i] = A[1 + i, 0] = 1
    for l in range(m):
        A[1 + 2 * l, 2 + 2 * l] = A[2 + 2 * l, 1 + 2 * l] = 1
    for j, (p, q) in enumerate(NE):
        for x in (p, q):
            A[1 + x, 1 + k + j] = A[1 + k + j, 1 + x] = 1
    A[1 + k:, 1 + k:] = np.asarray(e["X"], dtype=np.int64)
    assert (A == A.T).all() and not np.diag(A).any()
    assert (A @ A + A - (k - 2) * np.eye(n, dtype=np.int64) == 2).all(), "srg"
    flip = [int(v) for v in e["flip"]]
    T = np.array([0] + [1 + (i ^ 1) for i in range(k)] + [1 + k + flip[j] for j in range(nf)])
    assert (A[np.ix_(T, T)] == A).all() and [v for v in range(n) if T[v] == v] == [0]
    rep = [int(r) for r in e["rep"]]          # far indices, same orbit order as cached Q
    no = len(rep)
    V = [1 + k + r for r in rep]
    orb = {}
    for o, v in enumerate(V):
        orb[v] = orb[int(T[v])] = o
    assert len(orb) == nf
    base = [frozenset((NE[r][0] // 2, NE[r][1] // 2)) for r in rep]
    Q1 = np.zeros((no, no), dtype=np.int64)
    S1 = np.zeros((no, no), dtype=np.int64)
    for o in range(no):
        for o2 in range(no):
            a1, a2 = A[V[o], V[o2]], A[V[o], int(T[V[o2]])]
            Q1[o, o2] = a1 + a2
            S1[o, o2] = a1 - a2
    partner = []
    for o in range(no):
        com = [int(c) for c in np.nonzero(A[V[o]] & A[int(T[V[o]])])[0]]
        assert len(com) == 2 and orb[com[0]] == orb[com[1]]
        partner.append(orb[com[0]])
    assert all(partner[partner[o]] == o != partner[o] for o in range(no))
    byb = defaultdict(list)
    for o in range(no):
        byb[base[o]].append(o)
    assert all(len(v) == 2 for v in byb.values())
    mate = [None] * no
    for o1, o2 in byb.values():
        mate[o1], mate[o2] = o2, o1
    assert all(mate[mate[o]] == o != mate[o] for o in range(no))
    return dict(A=A, T=T, V=V, orb=orb, base=base, Q1=Q1, S1=S1, partner=partner, mate=mate,
                no=no, k=k)


def cycles_of(partner, mate, no):
    cyc = {}
    nc = 0
    for o0 in range(no):
        if o0 in cyc:
            continue
        o = o0
        while True:
            cyc[o] = cyc[mate[o]] = nc
            o = partner[mate[o]]
            if o == o0:
                break
        nc += 1
    return cyc


def btype(q):
    return "KLZ"[2 - q]


def features(st, Q, S, apex_fn):
    no, base, partner, mate = st["no"], st["base"], st["partner"], st["mate"]
    qb = {base[o]: int(Q[o, mate[o]]) for o in range(no)}
    cyc = cycles_of(partner, mate, no)
    feats = []
    for o in range(no):
        po = partner[o]
        f = Counter()
        nb = [w for w in range(no) if Q[o, w] == 1]
        for w in nb:
            key = ("n", btype(qb[base[w]]), len(base[w] & base[o]), len(base[w] & base[po]),
                   cyc[w] == cyc[o])
            f[key] += 1
        u = 0
        for i, w in enumerate(nb):
            for w2 in nb[i + 1:]:
                if Q[w, w2] == 1 and S[o, w] * S[w, w2] * S[w2, o] == -1:
                    u += 1
        f[("u",)] = u
        for w in apex_fn(o):
            if w is None:
                f[("apex", "pt")] += 1
            else:
                f[("apex", btype(qb[base[w]]), len(base[w] & base[o]), len(base[w] & base[po]))] += 1
        feats.append(f)
    return feats, cyc


def apex_m1(st):
    A, T, V, orb = st["A"], st["T"], st["V"], st["orb"]
    partner = st["partner"]

    def fn(o):
        y = V[o]
        zz = [int(x) for x in np.nonzero(A[y])[0] if orb.get(int(x)) == partner[o]]
        assert len(zz) == 2
        out = []
        for z in zz:
            c = [int(x) for x in np.nonzero(A[y] & A[z])[0]]
            assert len(c) == 1
            out.append(orb.get(c[0]))   # None for a point apex
        return sorted(out, key=lambda x: (x is None, x if x is not None else -1))
    return fn


def apex_m2(Q, partner, base):
    def fn(o):
        po = partner[o]
        ws = [w for w in range(len(partner)) if Q[o, w] == 1 and Q[w, po] == 1]
        kind = len(base[o] & base[po])
        assert len(ws) == 2 - kind, (o, ws, kind)
        out = ws + [None] * kind
        return sorted(out, key=lambda x: (x is None, x if x is not None else -1))
    return fn


def gf2_solve(rows, rhs):
    """Return (consistent, rank)."""
    rows = [r[:] for r in rows]
    rhs = rhs[:]
    nv = len(rows[0]) if rows else 0
    r = 0
    for c in range(nv):
        piv = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        rhs[r], rhs[piv] = rhs[piv], rhs[r]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                rows[i] = [a ^ b for a, b in zip(rows[i], rows[r])]
                rhs[i] ^= rhs[r]
        r += 1
    consistent = all(rhs[i] == 0 for i in range(r, len(rows)))
    return consistent, r


def main():
    data = pickle.load(open(PKL, "rb"))
    eqs = defaultdict(list)  # graph -> list of (featdiff Counter, rhs)
    nmismatch = 0
    norb = Counter()
    for e in data:
        st = structure(e)
        Q2 = np.asarray(e["Q"], dtype=np.int64)
        S2 = np.asarray(e["S"], dtype=np.int64)
        assert (Q2 == st["Q1"]).all(), "cached Q != rebuilt Q"
        f1, cyc = features(st, st["Q1"], st["S1"], apex_m1(st))
        f2, _ = features(st, Q2, S2, apex_m2(Q2, st["partner"], st["base"]))
        for o in range(st["no"]):
            if f1[o] != f2[o]:
                nmismatch += 1
        p, mt = st["partner"], st["mate"]
        for o in range(st["no"]):
            if p[o] == mt[o]:
                continue
            norb[e["graph"]] += 1
            eqs[e["graph"]].append(({**{kk: (f1[o][kk] + f1[mt[o]][kk]) % 2 for kk in set(f1[o]) | set(f1[mt[o]])}}, 1))
            eqs[e["graph"]].append(({**{kk: (f1[o][kk] + f1[p[o]][kk]) % 2 for kk in set(f1[o]) | set(f1[p[o]])}}, 0))
    keys = sorted({kk for g in eqs for d, _ in eqs[g] for kk in d}, key=str)
    res = {"method_mismatch_orbits": nmismatch, "nkeys": len(keys), "keys": [str(x) for x in keys],
           "orbits_on_cycles": dict(norb), "systems": {}}
    for name, gs in [("Gamma3", ["Gamma3"]), ("Gamma4", ["Gamma4"]), ("all", ["Gamma3", "Gamma4"])]:
        rows, rhs = [], []
        for g in gs:
            for d, b in eqs[g]:
                rows.append([d.get(kk, 0) for kk in keys])
                rhs.append(b)
        cons, rank = gf2_solve(rows, rhs)
        res["systems"][name] = {"equations": len(rows), "rank": rank, "consistent": cons}
    json.dump(res, open(OUT, "w"), indent=1)
    print("method mismatches (orbits):", nmismatch)
    print("feature keys:", len(keys))
    print("orbits on non-loop cycles:", dict(norb))
    for kname, v in res["systems"].items():
        print(kname, v)
    return 0


if __name__ == "__main__":
    sys.exit(main())
