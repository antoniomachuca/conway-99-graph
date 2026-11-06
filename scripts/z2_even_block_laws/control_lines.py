"""Control-line screen for the even-block laws (prompt 46), on q0_ctl.pkl.

For each of the 363 control involutions t and each line e through the fixed vertex a
(E_e = {2e, 2e+1}), records kappa, f, D, N_W, the edge labels, the blocks of <mu, nu, tau>
on the other lines, and the partner steps of the points off E_e.

Method A rebuilds the whole adjacency from NE and X and recomputes orbits, partner and mate.
Method B uses the cached Q table and rep/flip.  Both must agree.

Standard library and numpy only.  Writes JSONL (one record per (involution, line)) and a
summary table to stdout (at most 60 lines).
"""
import json
import pickle
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np

PKL = Path("/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl")
OUT_DIR = Path("/Users/antoniomachuca/conway_scratch/even_block_p46")
OUT_JSONL = OUT_DIR / "control_lines.jsonl"
STDOUT_MAX = 60


class UF:
    def __init__(self, items):
        self.p = {x: x for x in items}

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, x, y):
        rx, ry = self.find(x), self.find(y)
        if rx != ry:
            self.p[rx] = ry


def analyse(c, inv_idx, st, fh):
    m = int(c["m"])
    k = 2 * m
    graph = c["graph"]
    NE = [(int(p), int(q)) for p, q in c["NE"]]
    nf = len(NE)
    assert nf == 2 * m * (m - 1)
    n = 1 + k + nf

    def P(i):
        return 1 + i

    def F(j):
        return 1 + k + j

    # ---- Method A: full adjacency ----
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(k):
        A[0, P(i)] = A[P(i), 0] = 1
    for l in range(m):
        A[P(2 * l), P(2 * l + 1)] = A[P(2 * l + 1), P(2 * l)] = 1
    for j, (p, q) in enumerate(NE):
        assert p // 2 != q // 2
        for x in (p, q):
            A[P(x), F(j)] = A[F(j), P(x)] = 1
    X = np.asarray(c["X"], dtype=np.int64)
    assert X.shape == (nf, nf)
    A[1 + k:, 1 + k:] = X
    assert (A == A.T).all() and not np.diag(A).any(), "A not symmetric / loops"
    assert (A @ A + A - (k - 2) * np.eye(n, dtype=np.int64) == 2).all(), "not srg(n, k, 1, 2)"
    flip = [int(v) for v in c["flip"]]
    assert all(flip[flip[j]] == j and flip[j] != j for j in range(nf)), "flip not fpf involution"
    T = np.array([0] + [P(i ^ 1) for i in range(k)] + [F(flip[j]) for j in range(nf)])
    assert (A[np.ix_(T, T)] == A).all(), "t is not an automorphism"
    assert [v for v in range(n) if T[v] == v] == [0], "t does not fix only a"

    orbA = [None] * nf
    reps = []
    for j in range(nf):
        if orbA[j] is None:
            o = len(reps)
            orbA[j] = o
            orbA[flip[j]] = o
            reps.append(j)
    no = len(reps)
    assert no == nf // 2
    base = [frozenset((p // 2, q // 2)) for p, q in NE]
    obase = [base[r] for r in reps]
    partnerA = [None] * no
    for o, y in enumerate(reps):
        common = np.nonzero(A[F(y)] & A[F(flip[y])])[0]
        assert len(common) == 2 and all(int(v) >= 1 + k for v in common)
        z1, z2 = (int(v) - 1 - k for v in common)
        assert flip[z1] == z2, "common neighbours not swapped by flip"
        partnerA[o] = orbA[z1]
    assert all(partnerA[partnerA[o]] == o and partnerA[o] != o for o in range(no)), "partnerA"
    by_base = defaultdict(list)
    for o in range(no):
        by_base[obase[o]].append(o)
    assert len(by_base) == m * (m - 1) // 2 and all(len(v) == 2 for v in by_base.values())
    mate = [None] * no
    for o1, o2 in by_base.values():
        mate[o1], mate[o2] = o2, o1
    assert all(mate[mate[o]] == o and mate[o] != o for o in range(no)), "mate"
    Kset = {frozenset(int(v) for v in kk) for kk in c["K"]}
    K_A = {obase[o] for o in range(no) if partnerA[o] == mate[o]}
    assert K_A == Kset, "K bases (method A) != set(c['K'])"

    # ---- Method B: cached tables ----
    rep = [int(v) for v in c["rep"]]
    assert len(rep) == no
    orbB = [None] * nf
    for o, r in enumerate(rep):
        for j in (r, flip[r]):
            assert orbB[j] is None, "method B orbits not a partition"
            orbB[j] = o
    assert all(v is not None for v in orbB)
    Q = c["Q"]
    partnerB = []
    for o in range(no):
        cand = [o2 for o2 in range(no) if int(Q[o][o2]) == 2]
        assert len(cand) == 1, "partnerB not unique"
        partnerB.append(cand[0])
    toA = [orbA[rep[o]] for o in range(no)]
    assert sorted(toA) == list(range(no)), "method B -> A map not bijective"
    assert all(orbA[j] == toA[orbB[j]] for j in range(nf)), "orbit maps disagree"
    assert all(partnerA[toA[o]] == toA[partnerB[o]] for o in range(no)), "partnerA != partnerB"

    phi = c["phi"]
    idx = c["idx"]
    for e in range(m):
        p = 2 * e
        Y = [z for z in range(2 * m) if z // 2 != e]
        mu = {x: int(c["mu"][p][x]) for x in Y}
        nu = {x: int(c["nu"][p][x]) for x in Y}
        for h in (mu, nu):
            assert sorted(h.values()) == Y, "mu/nu not a permutation of Y"
            assert all(h[h[x]] == x and h[x] != x for x in Y), "mu/nu not fpf involution"

        Fix = {x for x in Y if mu[x] == nu[x]}
        kappa = sum(1 for b in Kset if e in b)
        f_num = len(Fix) - 2 * kappa
        assert f_num >= 0 and f_num % 2 == 0, "f_e not a non-negative integer"
        f = f_num // 2
        D = sum(1 for s in range(m) if s != e and ((2 * s in Fix) + (2 * s + 1 in Fix)) == 1)

        # N_W, loop as in scripts/z2_even_block/screen_pairing.py
        NW = 0
        phi_p = phi[p]
        for x in Y:
            for y in Y:
                if x < y and x // 2 != y // 2 and x % 2 == 0:
                    v = (x, y)
                    tv = tuple(sorted((x ^ 1, y ^ 1)))
                    if set(phi_p[idx[v]]) & set(phi_p[idx[tv]]):
                        NW += 1

        lab = {}
        for s in range(m):
            if s == e:
                continue
            a = mu[2 * s] == 2 * s + 1
            b = nu[2 * s] == 2 * s + 1
            lab[s] = "K" if (a and b) else "A" if a else "B" if b else "Z"
        Ke = {s for s in lab if lab[s] == "K"}
        assert Ke == {s for s in range(m) if s != e and frozenset((e, s)) in Kset}, "K labels"
        labels = "".join(lab[s] for s in range(m) if s != e)

        # blocks: orbits of <mu, nu, tau> on the lines s != e (tau fixes every line)
        uf = UF([s for s in range(m) if s != e])
        for z in Y:
            uf.union(z // 2, mu[z] // 2)
            uf.union(z // 2, nu[z] // 2)
        comp = defaultdict(list)
        for s in range(m):
            if s != e:
                comp[uf.find(s)].append(s)
        blocks = sorted(len(v) for v in comp.values())

        # partner steps
        step_rec = []
        mism = 0
        for x in Y:
            s = x // 2
            if s in Ke:
                continue
            j = idx[tuple(sorted((p, x)))]
            b2 = obase[partnerA[orbA[j]]]
            in_e, in_s = e in b2, s in b2
            assert not (in_e and in_s), "step both e and s"
            step = "e" if in_e else "s" if in_s else "0"
            b2B = base[rep[partnerB[orbB[j]]]]
            stepB = "e" if e in b2B else "s" if s in b2B else "0"
            assert stepB == step, "steps differ between method A and method B"
            if (step == "e") != (x in Fix):
                mism += 1
            step_rec.append((x, step))
        multiset = tuple(sorted(sv for _, sv in step_rec))

        st["lines"] += 1
        st["mism"] += mism
        st["main"][(graph, kappa, f, D, tuple(blocks), multiset)] += 1
        st["nw_eq"][(graph, NW == 2 * (m - 1) - len(Fix))] += 1
        st["nw_mod"][(graph, NW % 4)] += 1

        rec = {
            "graph": graph,
            "inv": inv_idx,
            "e": e,
            "kappa": kappa,
            "f": f,
            "D": D,
            "NW": NW,
            "labels": labels,
            "blocks": blocks,
            "steps": [[x, sv] for x, sv in step_rec],
            "dict_mismatch": mism,
        }
        fh.write(json.dumps(rec) + "\n")


def main():
    t0 = time.time()
    data = pickle.load(open(PKL, "rb"))
    assert len(data) == 363, len(data)
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    st = {"lines": 0, "mism": 0, "main": Counter(), "nw_eq": Counter(), "nw_mod": Counter()}
    with open(OUT_JSONL, "w") as fh:
        for i, c in enumerate(data):
            analyse(c, i, st, fh)

    head = [
        f"involutions: {len(data)}  lines: {st['lines']}",
        f"dictionary mismatches (total over all points): {st['mism']}",
        "(graph, kappa, f, D, blocks, sorted steps) -> count:",
    ]
    tail = ["N_W == 2(m-1) - |Fix| by graph (False, True):"]
    graphs = sorted({k[0] for k in st["nw_eq"]})
    for g in graphs:
        tail.append(f"  {g}: False={st['nw_eq'][(g, False)]} True={st['nw_eq'][(g, True)]}")
    tail.append("N_W mod 4 by graph:")
    for g in graphs:
        parts = [f"{r}={cnt}" for (gg, r), cnt in sorted(st["nw_mod"].items()) if gg == g]
        tail.append(f"  {g}: " + ", ".join(parts))
    items = sorted(st["main"].items())
    avail = STDOUT_MAX - len(head) - len(tail) - 1
    shown = items if len(items) <= avail else items[:avail]
    out = list(head)
    for key, cnt in shown:
        out.append(f"{key} -> {cnt}")
    if len(shown) < len(items):
        out.append(f"... {len(items) - len(shown)} more keys, see JSONL")
    out.extend(tail)
    assert len(out) <= STDOUT_MAX
    print("\n".join(out))
    print(f"elapsed {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
