# Copied 2026-11-05 from /Users/antoniomachuca/conway_scratch/partner_cycles_20261105/blocks_partner_screen.py, unchanged otherwise.
"""Second, independent screen (2026-11-05) of the partner/mate cycle observation, and of the
dictionary between closed star cycles and the blocks of note 57 section 1, on the 363 control
involutions of q0_ctl.pkl.

Independent of partner_cycles.py: it rebuilds the whole graph from NE (incidences with N(a))
and X (far-far adjacency), checks A^2 + A - (k-2)I = 2J, checks that t is an automorphism fixing
only a, and recomputes partner, mate and the rest from the full adjacency. Q is not read.

At each line l = {a, p, p'} through a it builds the 3(m-1) other lines through a, p, p', the
parallelism counts M_ap, M_ap', M_pp' (note 57 section 1), the blocks (components of the support
of M), the cross matrix N(i, j) = M_pp'(L_p(i), t L_p(j)) of each block, and, on the partner
side, Fix_l, kappa_l, f_l, N_W(l) and the closed star cycles at l.
"""
import pickle
from collections import Counter, defaultdict

import numpy as np

PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"


class UF:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, x, y):
        self.p[self.find(x)] = self.find(y)


def analyse(e):
    m = int(e["m"])
    k = 2 * m
    NE = [tuple(int(v) for v in pq) for pq in e["NE"]]
    nf = len(NE)
    assert nf == 2 * m * (m - 1)
    n = 1 + k + nf

    def P(i):
        return 1 + i

    def F(j):
        return 1 + k + j

    A = np.zeros((n, n), dtype=np.int64)
    for i in range(k):
        A[0, P(i)] = A[P(i), 0] = 1
    for l in range(m):
        A[P(2 * l), P(2 * l + 1)] = A[P(2 * l + 1), P(2 * l)] = 1
    for j, (p, q) in enumerate(NE):
        assert p // 2 != q // 2
        for x in (p, q):
            A[P(x), F(j)] = A[F(j), P(x)] = 1
    X = np.asarray(e["X"], dtype=np.int64)
    assert X.shape == (nf, nf)
    A[1 + k:, 1 + k:] = X
    assert (A == A.T).all() and not np.diag(A).any()
    assert (A @ A + A - (k - 2) * np.eye(n, dtype=np.int64) == 2).all(), "not srg(n, k, 1, 2)"
    flip = [int(v) for v in e["flip"]]
    T = np.array([0] + [P(i ^ 1) for i in range(k)] + [F(flip[j]) for j in range(nf)])
    assert (A[np.ix_(T, T)] == A).all(), "t is not an automorphism"
    assert [v for v in range(n) if T[v] == v] == [0]

    base = [frozenset((p // 2, q // 2)) for (p, q) in NE]
    orb, reps = {}, []
    for j in range(nf):
        if j not in orb:
            orb[j] = orb[flip[j]] = len(reps)
            reps.append(j)
    no = len(reps)
    obase = [base[r] for r in reps]
    partner = [None] * no
    for o, y in enumerate(reps):
        common = np.nonzero(A[F(y)] & A[F(flip[y])])[0]
        assert len(common) == 2 and all(c >= 1 + k for c in common)
        z1, z2 = (int(c) - 1 - k for c in common)
        assert flip[z1] == z2
        partner[o] = orb[z1]
    assert all(partner[partner[o]] == o != partner[o] for o in range(no))
    by_base = defaultdict(list)
    for o in range(no):
        by_base[obase[o]].append(o)
    assert len(by_base) == m * (m - 1) // 2 and all(len(v) == 2 for v in by_base.values())
    mate = [None] * no
    for o1, o2 in by_base.values():
        mate[o1], mate[o2] = o2, o1
    K = {b for b, (o1, o2) in by_base.items() if partner[o1] == o2}
    assert K == {frozenset(int(v) for v in kk) for kk in e["K"]}

    cycles, seen = [], set()
    for b0, (start, _) in by_base.items():
        if b0 in seen:
            continue
        seq, o = [], start
        while True:
            seq.append(obase[o])
            o = partner[mate[o]]
            if o == start:
                break
        assert len(set(seq)) == len(seq)
        seen.update(seq)
        cycles.append(seq)
    assert sum(len(c) for c in cycles) == m * (m - 1) // 2

    per_line = []
    point_mismatch = 0
    for l in range(m):
        pt, ptt = 2 * l, 2 * l + 1
        others = [f for f in range(m) if f != l]
        Xp = [j for j in range(nf) if pt in NE[j]]
        Xpp = [j for j in range(nf) if ptt in NE[j]]
        assert len(Xp) == len(Xpp) == k - 2

        def link(Xs):
            mu = {}
            for y in Xs:
                nb = [z for z in Xs if X[y, z]]
                assert len(nb) == 1
                mu[y] = nb[0]
            return mu, sorted({tuple(sorted((y, mu[y]))) for y in Xs})

        mup, Lp = link(Xp)
        _, Lpp = link(Xpp)
        assert len(Lp) == len(Lpp) == m - 1

        def other_point(j, x):
            return NE[j][0] if NE[j][1] == x else NE[j][1]

        fap = {other_point(j, pt): j for j in Xp}
        fapp = {other_point(j, ptt): j for j in Xpp}
        assert len(fap) == len(fapp) == k - 2
        fpp = {}
        for y in Xp:
            nb = [z for z in Xpp if X[y, z]]
            assert len(nb) == 1
            fpp[y] = nb[0]
        lid_p = {y: i for i, L in enumerate(Lp) for y in L}
        lid_pp = {y: i for i, L in enumerate(Lpp) for y in L}
        r = m - 1
        Map = np.zeros((r, r), dtype=int)
        Mapp = np.zeros((r, r), dtype=int)
        Mpp = np.zeros((r, r), dtype=int)
        for ia, f in enumerate(others):
            for q in (2 * f, 2 * f + 1):
                Map[ia, lid_p[fap[q]]] += 1
                Mapp[ia, lid_pp[fapp[q]]] += 1
        for y in Xp:
            Mpp[lid_p[y], lid_pp[fpp[y]]] += 1
        for M_ in (Map, Mapp, Mpp):
            assert (M_.sum(0) == 2).all() and (M_.sum(1) == 2).all()
        uf = UF(3 * r)
        for ia in range(r):
            for i in range(r):
                if Map[ia, i]:
                    uf.union(ia, r + i)
                if Mapp[ia, i]:
                    uf.union(ia, 2 * r + i)
        for i in range(r):
            for j in range(r):
                if Mpp[i, j]:
                    uf.union(r + i, 2 * r + j)
        comps = defaultdict(list)
        for v in range(3 * r):
            comps[uf.find(v)].append(v)
        tline = {i: Lpp.index(tuple(sorted(flip[y] for y in L))) for i, L in enumerate(Lp)}
        blocks = []
        for c in comps.values():
            al = sorted(others[v] for v in c if v < r)
            pl = [v - r for v in c if r <= v < 2 * r]
            ppl = [v - 2 * r for v in c if v >= 2 * r]
            assert len(al) == len(pl) == len(ppl), "unequal split"
            N = np.array([[Mpp[i, tline[i2]] for i2 in pl] for i in pl])
            assert (N == N.T).all(), "N not symmetric"
            blocks.append({"s": len(al), "al": tuple(al), "n2i": bool((np.diag(N) == 2).all()),
                           "diag": tuple(sorted(int(v) for v in np.diag(N)))})

        anchor = [o for o in range(no) if l in obase[o]]
        fix = {o for o in anchor if l in obase[partner[o]]}
        kappa = sum(1 for o in anchor if partner[o] == mate[o]) // 2
        f_l = sum(1 for o in anchor if l in obase[partner[o]] and partner[o] != mate[o]) // 2
        assert kappa == sum(1 for b in blocks if b["s"] == 1), "kappa != #(s = 1 blocks)"
        assert all(b["n2i"] for b in blocks if b["s"] == 1)
        stars = sorted((len(cy), tuple(sorted(next(iter(b - {l})) for b in cy)))
                       for cy in cycles if len(cy) >= 2 and all(l in b for b in cy))
        n2i_blocks = sorted((b["s"], b["al"]) for b in blocks if b["n2i"] and b["s"] >= 2)
        # note 39 item 1: for x in Fix with a star step, partner(O_x) = O_{mu x}
        for x, y in fap.items():
            o = orb[y]
            if o in fix and partner[o] != mate[o]:
                if partner[o] != orb[fap[other_point(mup[y], pt)]]:
                    point_mismatch += 1
        per_line.append({
            "pattern": tuple(sorted((b["s"] for b in blocks), reverse=True)),
            "blocktypes": tuple(sorted((b["s"], b["n2i"], b["diag"]) for b in blocks if b["s"] >= 2)),
            "kappa": kappa, "f": f_l, "NW": len(anchor) - len(fix),
            "tau_closed": all(mate[o] in fix for o in fix),
            "dict_ok": stars == n2i_blocks,
            "stars": tuple(s for s, _ in stars),
        })
    return {"cycle_lengths": tuple(sorted(len(c) for c in cycles if len(c) >= 2)),
            "K": len(K), "lines": per_line, "point_mismatch": point_mismatch}


def main():
    data = pickle.load(open(PKL, "rb"))
    by_graph = defaultdict(list)
    for e in data:
        by_graph[e["graph"]].append(analyse(e))
    for g, rs in sorted(by_graph.items()):
        print(f"== {g}: {len(rs)} involutions")
        print("  |K|, non-loop cycle lengths:", dict(Counter((r["K"], r["cycle_lengths"]) for r in rs)))
        lines = [ln for r in rs for ln in r["lines"]]
        print("  lines:", len(lines), " dictionary (closed stars == N=2I blocks, s>=2) ok:",
              sum(ln["dict_ok"] for ln in lines), " Fix mate-closed:", sum(ln["tau_closed"] for ln in lines),
              " point-level mismatches:", sum(r["point_mismatch"] for r in rs))
        print("  (pattern, kappa, f, N_W, star lengths):")
        for key, c in sorted(Counter((ln["pattern"], ln["kappa"], ln["f"], ln["NW"], ln["stars"])
                                     for ln in lines).items()):
            print("    ", key, c)
        print("  blocks with s >= 2 as (s, N=2I, diag of N):")
        for key, c in sorted(Counter(bt for ln in lines for bt in ln["blocktypes"]).items()):
            print("    ", key, c)


if __name__ == "__main__":
    main()
