"""Cycle table of the partner/mate walk on the 363 q0 control involutions (2026-11-05).

Input: q0_ctl.pkl (fields graph, m, NE, X, flip, rep, Q, K). Method A uses Q for the partner
and the base grouping for the mate; method B rebuilds the full srg(n, k, 1, 2) adjacency from
NE and X, checks the involution t, and recomputes partner and q from it. All asserts must pass.

Walk: start at an orbit o over an unvisited base; record base(o); o := P(M(o)); stop on return.
Output: cycle_table.jsonl (one record per non-loop cycle) and a summary on stdout.
"""
import json
import pickle
from collections import Counter, defaultdict

import numpy as np

PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"
OUT_DIR = "/Users/antoniomachuca/conway_scratch/partner_cycles_p45"
JSONL = OUT_DIR + "/cycle_table.jsonl"


def shared_line(b1, b2):
    inter = b1 & b2
    if len(inter) == 1:
        (x,) = inter
        return int(x)
    return None


def analyse(idx, e):
    graph = e["graph"]
    m = int(e["m"])
    k = 2 * m
    NE = [(int(p), int(q)) for p, q in e["NE"]]
    nf = len(NE)
    assert nf == 2 * m * (m - 1), (graph, idx, "nf")
    nb = m * (m - 1) // 2
    n = 1 + k + nf
    flip = [int(v) for v in e["flip"]]
    assert len(flip) == nf, (graph, idx, "flip length")
    rep = [int(v) for v in e["rep"]]
    no = len(rep)
    Q = [[int(v) for v in row] for row in e["Q"]]
    assert len(Q) == no and all(len(row) == no for row in Q), (graph, idx, "Q shape")

    def F(j):
        return 1 + k + j

    # Orbit map: every orbit is {rep[o], flip[rep[o]]}, and these cover all far vertices.
    orb = [None] * nf
    for o, r in enumerate(rep):
        assert flip[r] != r and orb[r] is None and orb[flip[r]] is None, (graph, idx, o)
        orb[r] = o
        orb[flip[r]] = o
    assert all(v is not None for v in orb), (graph, idx, "orbit cover")
    obase = [frozenset((NE[r][0] // 2, NE[r][1] // 2)) for r in rep]

    # ---- Method A: partner from Q, mate from base grouping ----
    partA = []
    for o in range(no):
        cand = [o2 for o2 in range(no) if Q[o][o2] == 2]
        assert len(cand) == 1, (graph, idx, "partner uniqueness", o, cand)
        partA.append(cand[0])
    by_base = defaultdict(list)
    for o in range(no):
        by_base[obase[o]].append(o)
    assert len(by_base) == nb, (graph, idx, "number of bases")
    assert all(len(v) == 2 for v in by_base.values()), (graph, idx, "two orbits per base")
    mate = [None] * no
    for v in by_base.values():
        o1, o2 = sorted(v)
        mate[o1] = o2
        mate[o2] = o1
    assert all(partA[partA[o]] == o and partA[o] != o for o in range(no)), (graph, idx, "P involution")
    assert all(mate[mate[o]] == o and mate[o] != o for o in range(no)), (graph, idx, "M involution")
    lohi = {b: tuple(sorted(v)) for b, v in by_base.items()}
    qA = {b: Q[lo][hi] for b, (lo, hi) in lohi.items()}
    K_A = {b for b, (lo, hi) in lohi.items() if partA[lo] == hi}
    K_e = {frozenset(int(v) for v in kk) for kk in e["K"]}
    assert K_A == K_e, (graph, idx, "K set from Q")

    # ---- Method B: rebuild the full adjacency A ----
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(k):
        A[0, 1 + i] = A[1 + i, 0] = 1
    for l in range(m):
        A[1 + 2 * l, 1 + 2 * l + 1] = A[1 + 2 * l + 1, 1 + 2 * l] = 1
    for j, (p, q) in enumerate(NE):
        assert p // 2 != q // 2, (graph, idx, "NE same line")
        for x in (p, q):
            A[1 + x, F(j)] = A[F(j), 1 + x] = 1
    X = np.asarray(e["X"], dtype=np.int64)
    assert X.shape == (nf, nf), (graph, idx, "X shape")
    A[1 + k:, 1 + k:] = X
    assert (A == A.T).all() and not np.diag(A).any(), (graph, idx, "A symmetric, zero diagonal")
    assert (A @ A + A - (k - 2) * np.eye(n, dtype=np.int64) == 2).all(), (graph, idx, "srg(n,k,1,2)")
    T = np.array([0] + [1 + (i ^ 1) for i in range(k)] + [F(flip[j]) for j in range(nf)])
    assert sorted(T.tolist()) == list(range(n)), (graph, idx, "T permutation")
    assert (A[np.ix_(T, T)] == A).all(), (graph, idx, "t is an automorphism")
    assert [v for v in range(n) if T[v] == v] == [0], (graph, idx, "Fix(t) = {a}")

    partB = []
    for o in range(no):
        y = rep[o]
        common = np.nonzero(A[F(y)] & A[F(flip[y])])[0]
        assert len(common) == 2 and all(int(c) >= 1 + k for c in common), (graph, idx, "common nbrs", o)
        z1, z2 = (int(c) - 1 - k for c in common)
        assert orb[z1] == orb[z2], (graph, idx, "common pair in one orbit", o)
        partB.append(orb[z1])
    assert partB == partA, (graph, idx, "partner A vs B")

    qB = {}
    for b, (lo, hi) in lohi.items():
        qB[b] = int(A[F(rep[lo]), F(rep[hi])] + A[F(rep[lo]), F(flip[rep[hi]])])
    assert qB == qA, (graph, idx, "q A vs B")

    # ---- Walk ----
    cycles = []
    seen = set()
    for b0 in by_base:
        if b0 in seen:
            continue
        start = lohi[b0][0]
        seq = []
        o = start
        while True:
            seq.append(o)
            assert len(seq) <= no, (graph, idx, "walk does not close")
            o = partA[mate[o]]
            if o == start:
                break
        bset = [obase[x] for x in seq]
        assert len(set(bset)) == len(bset), (graph, idx, "base repeated in cycle")
        seen.update(bset)
        cycles.append(seq)
    assert sum(len(c) for c in cycles) == nb, (graph, idx, "sum of cycle lengths")
    loop_bases = {obase[c[0]] for c in cycles if len(c) == 1}
    assert loop_bases == K_e, (graph, idx, "loop bases vs K")

    # ---- Records for non-loop cycles ----
    recs = []
    for seq in cycles:
        L = len(seq)
        if L < 2:
            continue
        bl = []
        for i, oi in enumerate(seq):
            prev = seq[i - 1]
            assert partA[oi] == mate[prev], (graph, idx, "entry step")
            bi = obase[oi]
            b_in = obase[partA[oi]]
            kin = len(bi & b_in)
            lin = shared_line(bi, b_in)
            mo = mate[oi]
            pmo = partA[mo]
            assert pmo == seq[(i + 1) % L], (graph, idx, "exit step")
            b_out = obase[pmo]
            kout = len(obase[mo] & b_out)
            lout = shared_line(obase[mo], b_out)
            bl.append({
                "base": sorted(int(v) for v in bi),
                "q": qA[bi],
                "kind_in": kin,
                "line_in": lin,
                "kind_out": kout,
                "line_out": lout,
            })
        for i in range(L):
            assert bl[i]["kind_in"] == bl[i - 1]["kind_out"], (graph, idx, "kind in/out match")
            assert bl[i]["line_in"] == bl[i - 1]["line_out"], (graph, idx, "line in/out match")
        recs.append({"graph": graph, "inv": idx, "len": L, "bases": bl})
    return recs


def main():
    with open(PKL, "rb") as f:
        data = pickle.load(f)
    assert isinstance(data, list) and len(data) == 363, "expected 363 involutions"
    n_inv = Counter()
    n_cyc = Counter()
    cnt = Counter()
    all_recs = []
    for idx, e in enumerate(data):
        recs = analyse(idx, e)
        n_inv[e["graph"]] += 1
        for r in recs:
            n_cyc[r["graph"]] += 1
            cnt[(r["graph"], r["len"], tuple(b["kind_out"] for b in r["bases"]))] += 1
        all_recs.extend(recs)
    with open(JSONL, "w") as f:
        for r in all_recs:
            f.write(json.dumps(r) + "\n")
    for key in sorted(cnt):
        print(f"{key[0]}  len={key[1]}  kind_out={list(key[2])}  count={cnt[key]}")
    for g in sorted(n_inv):
        print(f"graph={g} involutions={n_inv[g]} non_loop_cycles={n_cyc[g]}")
    print("ALL ASSERTS PASSED")


if __name__ == "__main__":
    main()
