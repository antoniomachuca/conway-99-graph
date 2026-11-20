"""Prompt 45 lead 2 (exploration, EXPLORED): the kind-0 cycles of the controls.

Rebuilds the graph from NE and X (Q and S of the pickle are not read). For every non-loop
partner cycle it walks o -> M o -> P M o, and for every partner step u-orbit -> P(u-orbit)
records, at the vertex level, the two apexes: c = the third vertex of the triangle on u--z,
d = the third vertex on u--tz (z, tz the two vertices of the partner orbit). It records the
apex orbits, their bases, q of those bases, whether the apex orbits lie on the same cycle,
and the line multiset of the cycle.

Output: explore_kind0.jsonl (one record per cycle) and a summary on stdout.
"""
import json
import pickle
import sys
from collections import Counter, defaultdict

import numpy as np

PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"
OUT = "/Users/antoniomachuca/conway_scratch/partner_cycles_p45/explore_kind0.jsonl"


def build(e):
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
    assert (A @ A + A - (k - 2) * np.eye(n, dtype=np.int64) == 2).all()
    flip = [int(v) for v in e["flip"]]
    T = np.array([0] + [1 + (i ^ 1) for i in range(k)] + [1 + k + flip[j] for j in range(nf)])
    assert (A[np.ix_(T, T)] == A).all() and [v for v in range(n) if T[v] == v] == [0]
    return m, k, NE, nf, n, A, T


def analyse(e):
    m, k, NE, nf, n, A, T = build(e)
    F = lambda j: 1 + k + j
    orb = {}
    reps = []
    for j in range(nf):
        if F(j) not in orb:
            orb[F(j)] = orb[int(T[F(j)])] = len(reps)
            reps.append(F(j))
    for i in range(k):  # line orbits get labels ('L', line)
        orb[1 + i] = ("L", i // 2)
    no = len(reps)
    base = [frozenset((NE[r - 1 - k][0] // 2, NE[r - 1 - k][1] // 2)) for r in reps]
    partner = []
    for o, y in enumerate(reps):
        com = [int(c) for c in np.nonzero(A[y] & A[int(T[y])])[0]]
        assert len(com) == 2 and orb[com[0]] == orb[com[1]]
        partner.append(orb[com[0]])
    assert all(partner[partner[o]] == o != partner[o] for o in range(no))
    byb = defaultdict(list)
    for o in range(no):
        byb[base[o]].append(o)
    mate = [None] * no
    for o1, o2 in byb.values():
        mate[o1], mate[o2] = o2, o1
    qb = {b: int(A[reps[o1], reps[o2]] + A[reps[o1], int(T[reps[o2]])]) for b, (o1, o2) in byb.items()}
    cyc_of = {}
    cycles = []
    for o0 in range(no):
        if o0 in cyc_of:
            continue
        seq, o = [], o0
        while True:
            seq.append(o)
            seq.append(mate[o])
            o = partner[mate[o]]
            if o == o0:
                break
        for x in seq:
            cyc_of[x] = len(cycles)
        cycles.append(seq)

    def apex(u, v):
        c = [int(x) for x in np.nonzero(A[u] & A[v])[0]]
        assert len(c) == 1
        return c[0]

    recs = []
    for ci, seq in enumerate(cycles):
        L = len(seq) // 2
        if L == 1:
            continue
        steps = []
        for i in range(L):
            o_in, o_out = seq[2 * i], seq[2 * i + 1]   # o_out = mate(o_in)
            po = partner[o_out]
            assert po == seq[(2 * i + 2) % len(seq)]
            u = reps[o_out]
            zz = [int(x) for x in np.nonzero(A[u])[0] if orb.get(int(x)) == po]
            assert len(zz) == 2
            info = []
            for z in zz:
                c = apex(u, z)
                oc = orb[c]
                if isinstance(oc, tuple):
                    info.append({"apex": "point", "line": oc[1]})
                else:
                    info.append({"apex": "far", "orbit": oc, "base": sorted(base[oc]),
                                 "q": qb[base[oc]], "same_cycle": cyc_of[oc] == ci,
                                 "apex_is_K": partner[oc] == mate[oc],
                                 "touch": len(base[oc] & (base[o_out] | base[po]))})
            steps.append({"from": sorted(base[o_out]), "to": sorted(base[po]),
                          "kind": len(base[o_out] & base[po]), "apexes": info})
        lines = Counter(l for i in range(L) for l in base[seq[2 * i]])
        recs.append({"graph": e["graph"], "len": L, "steps": steps,
                     "line_deg": sorted(lines.values(), reverse=True)})
    return recs


def main():
    data = pickle.load(open(PKL, "rb"))
    allrec = []
    for idx, e in enumerate(data):
        if e["graph"] not in ("Gamma3", "Gamma4"):
            continue
        for r in analyse(e):
            r["inv"] = idx
            allrec.append(r)
    with open(OUT, "w") as f:
        for r in allrec:
            f.write(json.dumps(r) + "\n")
    summ = Counter()
    for r in allrec:
        sig = []
        for s in r["steps"]:
            a = tuple(sorted(
                ("pt",) if x["apex"] == "point" else
                ("far", x["q"], x["same_cycle"], x["apex_is_K"], x["touch"]) for x in s["apexes"]))
            sig.append((s["kind"], a))
        summ[(r["graph"], r["len"], tuple(r["line_deg"]), tuple(sorted(Counter(sig).items())))] += 1
    for key, c in sorted(summ.items()):
        print(c, key)
    print("records", len(allrec))


if __name__ == "__main__":
    sys.exit(main())
