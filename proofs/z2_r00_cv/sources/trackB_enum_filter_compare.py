#!/usr/bin/env python3
"""Filter (Q,S) orbit representatives from the definition and compare with the on-disk catalog.

Exact integers only.  PSD test: a real symmetric M is PSD iff every coefficient e_k of
det(xI + M) is >= 0 (Faddeev-LeVerrier over the integers); rank = number of nonzero e_k.
usage: filter_compare.py reps.txt orbits_binary catalog.txt meta.tsv
"""
import subprocess
import sys
from itertools import combinations

N = 12
LINES = [(0, j) for j in range(1, 7)]  # the six bases on line 0; orbits 2c, 2c+1 are mates


def g_vec(o):
    i, j = LINES[o // 2]
    v = [0] * 7
    v[i] = 1
    v[j] = -1 if o % 2 else 1
    return v


GV = [g_vec(o) for o in range(N)]
E = [[abs(x) for x in v] for v in GV]
MQ = [[sum(a * b for a, b in zip(E[o], E[p])) for p in range(N)] for o in range(N)]
GG = [[sum(a * b for a, b in zip(GV[o], GV[p])) for p in range(N)] for o in range(N)]


def charcoef(M):
    n = len(M)
    A = [[-M[i][j] for j in range(n)] for i in range(n)]  # det(xI - A) = det(xI + M)
    B = [[int(i == j) for j in range(n)] for i in range(n)]
    out = []
    for k in range(1, n + 1):
        AB = [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        tr = sum(AB[i][i] for i in range(n))
        assert tr % k == 0
        c = -tr // k
        out.append(c)
        B = [[AB[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]
    assert all(x == 0 for row in B for x in row)
    return out


def psd_rank(M, rmax):
    e = charcoef(M)
    if any(c < 0 for c in e):
        return False
    rank = max([k + 1 for k, c in enumerate(e) if c] or [0])
    return rank <= rmax


def matrices(Q, S):
    d = lambda i, j: int(i == j)
    R = range(N)
    return {
        "sQ": ([[6 * d(i, j) + 1 - MQ[i][j] - 2 * Q[i][j] for j in R] for i in R], 15),
        "sS": ([[12 * d(i, j) - GG[i][j] - 4 * S[i][j] for j in R] for i in R], 15),
        "rS": ([[12 * d(i, j) - GG[i][j] + 3 * S[i][j] for j in R] for i in R], 20),
        "rQ": ([[60 * d(i, j) - 4 - 3 * MQ[i][j] + 15 * Q[i][j] for j in R] for i in R], 20),
    }


def base_conditions(Q, S):
    for o in range(N):
        assert Q[o][o] == 0 and S[o][o] == 0 and Q[o][o ^ 1] <= 1
        assert sum(Q[o]) == 4 - 2 * E[o][0] and sum(S[o]) == 0 and Q[o].count(2) <= 1
        for p in range(N):
            assert Q[o][p] == Q[p][o] and S[o][p] == S[p][o]
            assert Q[o][p] in (0, 1, 2) and S[o][p] in (-1, 0, 1)
            assert (Q[o][p] == 1) == (S[o][p] != 0)


def pairwise_ok(Q, S):
    for o, p in combinations(range(N), 2):
        dq = 4 - MQ[o][p] - Q[o][p] - sum(Q[o][w] * Q[w][p] for w in range(N))
        ds = -GG[o][p] - S[o][p] - sum(S[o][w] * S[w][p] for w in range(N))
        if dq < abs(ds) or (dq - ds) % 2:
            return False
    return True


def bu3_ok(Q):
    for T in combinations(range(6), 3):
        inside = [2 * c + b for c in T for b in (0, 1)]
        if all(Q[o][p] == 0 for o in inside for p in range(N) if p not in inside):
            return False
    return True


def stratum(Q):
    if any(Q[o][p] == 2 and o // 2 != p // 2 for o in range(N) for p in range(N)):
        return "star", 0
    if any(Q[o][o ^ 1] == 1 for o in range(N)):
        return "single_arc", 1
    c4 = any(
        Q[a][b] == Q[b][c] == Q[c][d] == Q[d][a] == 1
        for a in range(N) for b in range(N) for c in range(N) for d in range(N)
        if len({a, b, c, d}) == 4
    )
    return "kneser0", 2 if c4 else 3


def unpack(v):
    return ([v[12 * i:12 * i + 12] for i in range(12)],
            [v[144 + 12 * i:156 + 12 * i] for i in range(12)])


def read_catalog(path):
    toks, bids = [], []
    for line in open(path):
        if line.startswith("#"):
            bids.append(dict(kv.split("=") for kv in line[1:].split()))
            continue
        toks.extend(line.split())
    p = toks.index("ROOTS") + 1
    blocks = []
    while p < len(toks):
        n = int(toks[p]); p += 1
        assert n == 12 and [int(x) for x in toks[p:p + n]] == list(range(12))
        p += n
        m = int(toks[p]); p += 1 + m
        vals = [int(x) for x in toks[p:p + 288]]
        assert len(vals) == 288
        p += 288
        blocks.append(vals)
    assert len(blocks) == len(bids) == int(toks[toks.index("N") + 1])
    return blocks, bids


def main():
    reps_path, binary, cat_path, meta_path = sys.argv[1:5]
    mine, counts = {}, dict.fromkeys(
        ["QS_orbits", "fail_pairwise", "fail_psd_sQ_rQ", "fail_psd_sS_rS", "pre_bu3", "fail_bu3", "final"], 0)
    lab = dict.fromkeys(counts, 0)
    strata_pre, strata_final, lab_strata = {}, {}, {}
    q_all, q_final = set(), set()

    def hit(name, w):
        counts[name] += 1
        lab[name] += w

    for line in open(reps_path):
        f = line.split()
        w, qid, vals = int(f[0]), int(f[1]), [int(x) for x in f[2:]]
        Q, S = unpack(vals)
        base_conditions(Q, S)
        hit("QS_orbits", w)
        q_all.add(qid)
        if not pairwise_ok(Q, S):
            hit("fail_pairwise", w)
            continue
        M = matrices(Q, S)
        if not all(psd_rank(*M[t]) for t in ("sQ", "rQ")):
            hit("fail_psd_sQ_rQ", w)
            continue
        if not all(psd_rank(*M[t]) for t in ("sS", "rS")):
            hit("fail_psd_sS_rS", w)
            continue
        hit("pre_bu3", w)
        name, tier = stratum(Q)
        strata_pre[name] = strata_pre.get(name, 0) + 1
        if not bu3_ok(Q):
            hit("fail_bu3", w)
            continue
        hit("final", w)
        q_final.add(qid)
        strata_final[name] = strata_final.get(name, 0) + 1
        lab_strata[name] = lab_strata.get(name, 0) + w
        key = tuple(vals)
        assert key not in mine
        mine[key] = (name, tier, w)

    for k in counts:
        print(f"{k} orbits={counts[k]} labelled={lab[k]}")
    print("strata_pre_bu3", dict(sorted(strata_pre.items())))
    print("strata_final", dict(sorted(strata_final.items())))
    print("strata_final_labelled", dict(sorted(lab_strata.items())))
    print("distinct_Q_orbits_with_S", len(q_all), "in_final", len(q_final))

    blocks, bids = read_catalog(cat_path)
    for v in blocks:
        base_conditions(*unpack(v))
    inp = "".join(" ".join(map(str, v)) + "\n" for v in blocks)
    out = subprocess.run([binary, "canon"], input=inp, capture_output=True, text=True, check=True).stdout
    theirs = [tuple(map(int, l.split())) for l in out.splitlines()]
    assert len(theirs) == len(blocks)
    ts = set(theirs)
    print("catalog_blocks", len(blocks), "distinct_canonical", len(ts))
    print("catalog_minus_mine", len(ts - set(mine)))
    print("mine_minus_catalog", len(set(mine) - ts))

    meta = [l.rstrip("\n").split("\t") for l in open(meta_path)]
    head, rows = meta[0], [dict(zip(meta[0], r)) for r in meta[1:]]
    print("meta_columns", head)
    bad_s = bad_t = bad_id = 0
    for bid, (key, hdr, row) in enumerate(zip(theirs, bids, rows)):
        if int(hdr["bid"]) != bid or int(row["bid"]) != bid:
            bad_id += 1
        if key not in mine:
            continue
        name, tier, _ = mine[key]
        if row["stratum"] != name or hdr["stratum"] != name:
            bad_s += 1
        t_meta = int(row["hier_tier"])
        if t_meta != min(tier, 2) or (name == "kneser0" and int(row["no_c4"]) != int(tier == 3)):
            bad_t += 1
    print("meta_rows", len(rows), "bid_mismatch", bad_id, "stratum_mismatch", bad_s, "tier_or_noc4_mismatch", bad_t)


if __name__ == "__main__":
    main()
