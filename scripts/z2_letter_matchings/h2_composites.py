#!/usr/bin/env python3
"""Prompt 47 section 2 (H2): letter matchings and composites at K bases.

Run through the wrapper from the working directory:
  python3 -I -B scripts/z2_letter_matchings/h2_composites.py GRAPH [START END]
START (inclusive) and END (exclusive) index the records of GRAPH in pickle order.
Without them all records of GRAPH are processed.

Writes OUT/pieces/<tag>.jsonl, OUT/pieces/<tag>.summary.json, OUT/pieces/<tag>.out.

Method A: numpy adjacency from p46_screens.build; matchings by submatrix sums.
Method B: plain Python from the raw X, NE and flip lists (sets and dicts).
Shared by both methods (helpers only): ctype, sign_of, all_mult_even,
even_mult_even, walk_perm, facts_of, flat.
"""
import json
import os
import pickle
import re
import sys
import time
from collections import Counter

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "z2_even_block_laws"))
from p46_screens import build  # noqa: E402

PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"
OUT = "/Users/antoniomachuca/conway_scratch/letter_matchings_p47/h2"

CLASSES = ["Fp", "Fpp", "Fq", "Fqq", "Vpq", "Vpqq", "Vppq", "Vppqq"]
CELL_KEYS = ["Vpq", "Vpqq", "Vppq", "Vppqq"]
VC = {"Vpq": ("p", "q"), "Vpqq": ("p", "qq"), "Vppq": ("pp", "q"), "Vppqq": ("pp", "qq")}
FKEY = {"p": "Fp", "pp": "Fpp", "q": "Fq", "qq": "Fqq"}
SIG_CELLS = [("Vpq", "p", "q"), ("Vpqq", "p", "qq"), ("Vppq", "pp", "q"), ("Vppqq", "pp", "qq")]
M14 = [
    ("Fp", "Fpp"), ("Fq", "Fqq"),
    ("Fp", "Vpq"), ("Fp", "Vpqq"), ("Fpp", "Vppq"), ("Fpp", "Vppqq"),
    ("Fq", "Vpq"), ("Fq", "Vppq"), ("Fqq", "Vpqq"), ("Fqq", "Vppqq"),
    ("Vpq", "Vpqq"), ("Vpq", "Vppq"), ("Vpqq", "Vppqq"), ("Vppq", "Vppqq"),
]
M14_SET = set(M14) | {(b, a) for (a, b) in M14}
WALKS = {
    "Dp": ["Fp", "Vpq", "Vpqq"],
    "Dp'": ["Fpp", "Vppq", "Vppqq"],
    "Dq": ["Fq", "Vpq", "Vppq"],
    "Dq'": ["Fqq", "Vpqq", "Vppqq"],
    "Sq": ["Vpq", "Vpqq", "Vppqq", "Vppq"],
    "ge": ["Fp", "Fpp", "Vppq", "Vpq"],
    "gf": ["Fq", "Fqq", "Vpqq", "Vpq"],
    "tge": ["Fpp", "Fp", "Vpqq", "Vppqq"],
    "tgf": ["Fqq", "Fq", "Vppq", "Vppqq"],
    "He": ["Fp", "Vpq", "Vppq", "Fpp", "Vppqq", "Vpqq"],
    "Hf": ["Fq", "Vpq", "Vpqq", "Fqq", "Vppqq", "Vppq"],
    "X": ["Fp", "Vpq", "Fq", "Fqq", "Vppqq", "Fpp"],
}


# ---------------------------------------------------------------- helpers (shared)
def ctype(perm):
    """Sorted tuple of cycle lengths of a permutation given as a dict."""
    seen = set()
    lens = []
    for s in perm:
        if s in seen:
            continue
        length = 0
        x = s
        while True:
            seen.add(x)
            length += 1
            x = perm[x]
            if x == s:
                break
        lens.append(length)
    return tuple(sorted(lens))


def sign_of(t):
    return 1 if sum(1 for L in t if L % 2 == 0) % 2 == 0 else -1


def all_mult_even(t):
    return all(v % 2 == 0 for v in Counter(t).values())


def even_mult_even(t):
    return all(v % 2 == 0 for v in Counter(L for L in t if L % 2 == 0).values())


def tstr(t):
    return ",".join(str(L) for L in t)


def walk_perm(M, cls, walk):
    """Permutation of cls[walk[0]] obtained by following the closed walk."""
    r = len(walk)
    perm = {}
    for v in cls[walk[0]]:
        cur = v
        for i in range(r):
            cur = M[(walk[i], walk[(i + 1) % r])][cur]
        perm[v] = cur
    assert set(perm.values()) == set(cls[walk[0]]), ("walk not closed", walk)
    return perm


def facts_of(T, sq_b2):
    sg = sign_of
    return {
        "tDp": T["Dp"] == T["Dp'"],
        "tDq": T["Dq"] == T["Dq'"],
        "tge": T["ge"] == T["tge"],
        "tgf": T["gf"] == T["tgf"],
        "rung_e": sg(T["rung_e"]) == 1,
        "rung_f": sg(T["rung_f"]) == 1,
        "Sq_sign": sg(T["Sq"]) == 1,
        "Sq_square": even_mult_even(T["Sq"]),
        "He_square": even_mult_even(T["He"]),
        "Hf_square": even_mult_even(T["Hf"]),
        "Sq_B2": bool(sq_b2),
        "X_pair": all_mult_even(T["X"]),
        "X_sign": sg(T["X"]) == 1,
        "rel": sg(T["ge"]) * sg(T["gf"]) == sg(T["Dp"]) * sg(T["Dq"]),
    }


def flat(R):
    d = {"t:" + n: t for n, t in R["types"].items()}
    d["sq_b2"] = R["sq_b2"]
    d["lab_e"] = R["lab_e"]
    d["lab_f"] = R["lab_f"]
    return d


# ---------------------------------------------------------------- method A (numpy)
class MethodA:
    name = "A"

    def __init__(self, rec):
        self.m, self.k, NE, self.nf, self.A, self.F, self.flip, self.idx = build(rec)
        self.NE = [(int(a), int(b)) for a, b in NE]
        FP = self.A[1:1 + self.k, 1 + self.k:].T
        for j, (a, b) in enumerate(self.NE):
            assert set(np.nonzero(FP[j])[0].tolist()) == {a, b}, "point adjacency"

    def far(self, x, y):
        return int(self.idx[(min(x, y), max(x, y))])

    def is_K(self, e, f):
        F = self.F
        a = self.far(2 * e, 2 * f)
        b = self.far(2 * e, 2 * f + 1)
        c = self.far(2 * e + 1, 2 * f)
        d = self.far(2 * e + 1, 2 * f + 1)
        return bool(F[a, b] and F[a, c] and F[d, b] and F[d, c] and not F[a, d] and not F[b, c])

    def base(self, e, f):
        m, k, F, NE, flip = self.m, self.k, self.F, self.NE, self.flip
        pts = {"p": 2 * e, "pp": 2 * e + 1, "q": 2 * f, "qq": 2 * f + 1}
        PT = [x for x in range(k) if x // 2 not in (e, f)]
        PTs = set(PT)
        cls = {}
        for key, z in (("Fp", "p"), ("Fpp", "pp"), ("Fq", "q"), ("Fqq", "qq")):
            cls[key] = [self.far(pts[z], x) for x in PT]
        cid = {key: self.far(pts[y], pts[z]) for key, (y, z) in VC.items()}
        V4 = [cid[key] for key in CELL_KEYS]
        sub = F[np.ix_(V4, V4)]
        assert (sub.sum(axis=1) == 2).all(), "V_K not a 4-cycle"
        W = [j for j in range(self.nf) if NE[j][0] in PTs and NE[j][1] in PTs]
        for key in CELL_KEYS:
            cls[key] = [j for j in W if F[j, cid[key]]]
        for key in CLASSES:
            assert len(cls[key]) == k - 4, ("class size", key, len(cls[key]))
        cellv = [j for key in CELL_KEYS for j in cls[key]]
        assert len(set(cellv)) == len(cellv), "cells not disjoint"
        M = {}
        for a, b in M14:
            X, Y = cls[a], cls[b]
            S = F[np.ix_(X, Y)]
            assert (S.sum(axis=1) == 1).all() and (S.sum(axis=0) == 1).all(), ("matching", a, b)
            fwd = {X[i]: Y[int(S[i].argmax())] for i in range(len(X))}
            M[(a, b)] = fwd
            M[(b, a)] = {v: u for u, v in fwd.items()}
        for key in CLASSES:
            X = cls[key]
            S = F[np.ix_(X, X)]
            assert (S.sum(axis=1) == 1).all(), ("internal matching", key)

        types = {}
        for name, walk in WALKS.items():
            types[name] = ctype(walk_perm(M, cls, walk))
        m1, m2 = M[("Vpq", "Vpqq")], M[("Vpqq", "Vppqq")]
        Bf = {v: int(flip[m2[m1[v]]]) for v in cls["Vpq"]}
        assert set(Bf.values()) == set(cls["Vpq"]), "B does not map Vpq onto Vpq"
        sq = walk_perm(M, cls, WALKS["Sq"])
        sq_b2 = all(sq[v] == Bf[Bf[v]] for v in cls["Vpq"])

        def other(j, z):
            a, b = NE[j]
            assert z in (a, b)
            return b if a == z else a

        def pperm(fn):
            out = {x: fn(x) for x in PT}
            assert sorted(out.values()) == sorted(PT), "not a permutation of P_T"
            return out

        def rung(zA, zB):
            return pperm(lambda x: other(M[(FKEY[zA], FKEY[zB])][self.far(pts[zA], x)], pts[zB]))

        def sigma_cell(cell, y, z):
            def fn(x):
                w = M[(FKEY[y], cell)][self.far(pts[y], x)]
                return other(M[(cell, FKEY[z])][w], pts[z])
            return pperm(fn)

        sig_pq = pperm(lambda x: other(M[("Vpq", "Fq")][M[("Fp", "Vpq")][self.far(pts["p"], x)]], pts["q"]))
        types["rung_e"] = ctype(rung("p", "pp"))
        types["rung_f"] = ctype(rung("q", "qq"))
        types["sig_pq"] = ctype(sig_pq)
        for cell, y, z in SIG_CELLS:
            types["sig_" + cell] = ctype(sigma_cell(cell, y, z))

        lines = [s for s in range(m) if s not in (e, f)]

        def labels(pt, own):
            Y = [y for y in range(k) if y // 2 != own]
            out = []
            for s in lines:
                mu_all, nu_all = True, True
                for x in (2 * s, 2 * s + 1):
                    jx = self.far(pt, x)
                    vm = [y for y in Y if F[jx, self.far(pt, y)]]
                    vn = [z for z in Y if F[jx, self.far(pt + 1, z)]]
                    assert len(vm) == 1 and len(vn) == 1, "star map not unique"
                    mu_all = mu_all and (vm[0] == (x ^ 1))
                    nu_all = nu_all and ((vn[0] ^ 1) == (x ^ 1))
                lab = "K" if (mu_all and nu_all) else "A" if mu_all else "B" if nu_all else "Z"
                out.append([s, lab])
            return out

        return {"types": types, "sq_b2": bool(sq_b2),
                "lab_e": labels(pts["p"], e), "lab_f": labels(pts["q"], f)}


# ---------------------------------------------------------------- method B (plain Python)
class MethodB:
    name = "B"

    def __init__(self, rec):
        self.m = int(rec["m"])
        self.k = 2 * self.m
        self.NE = [(int(a), int(b)) for a, b in rec["NE"]]
        self.nf = len(self.NE)
        assert self.nf == 2 * self.m * (self.m - 1)
        Xl = rec["X"].tolist()
        self.nb = [set(i for i in range(self.nf) if Xl[j][i]) for j in range(self.nf)]
        for j in range(self.nf):
            assert j not in self.nb[j]
            for i in self.nb[j]:
                assert j in self.nb[i], "X not symmetric"
        self.flip = [int(v) for v in rec["flip"]]
        self.idx = {}
        for j, (a, b) in enumerate(self.NE):
            assert a // 2 != b // 2
            self.idx[(min(a, b), max(a, b))] = j
        assert len(self.idx) == self.nf

    def far(self, x, y):
        return self.idx[(min(x, y), max(x, y))]

    def is_K(self, e, f):
        nb = self.nb
        a = self.far(2 * e, 2 * f)
        b = self.far(2 * e, 2 * f + 1)
        c = self.far(2 * e + 1, 2 * f)
        d = self.far(2 * e + 1, 2 * f + 1)
        return (b in nb[a] and c in nb[a] and b in nb[d] and c in nb[d]
                and d not in nb[a] and c not in nb[b])

    def base(self, e, f):
        m, k, nb, NE, flip = self.m, self.k, self.nb, self.NE, self.flip
        pts = {"p": 2 * e, "pp": 2 * e + 1, "q": 2 * f, "qq": 2 * f + 1}
        PT = [x for x in range(k) if x // 2 not in (e, f)]
        PTs = set(PT)
        cls = {}
        for key, z in (("Fp", "p"), ("Fpp", "pp"), ("Fq", "q"), ("Fqq", "qq")):
            cls[key] = [self.far(pts[z], x) for x in PT]
        cid = {key: self.far(pts[y], pts[z]) for key, (y, z) in VC.items()}
        V4 = [cid[key] for key in CELL_KEYS]
        for u in V4:
            assert len([v for v in V4 if v in nb[u]]) == 2, "V_K not a 4-cycle"
        W = [j for j in range(self.nf) if NE[j][0] in PTs and NE[j][1] in PTs]
        for key in CELL_KEYS:
            cls[key] = [j for j in W if cid[key] in nb[j]]
        for key in CLASSES:
            assert len(cls[key]) == k - 4, ("class size", key, len(cls[key]))
        cellv = [j for key in CELL_KEYS for j in cls[key]]
        assert len(set(cellv)) == len(cellv), "cells not disjoint"
        M = {}
        for a, b in M14:
            X, Y = cls[a], cls[b]
            fwd = {}
            for u in X:
                cand = [v for v in Y if v in nb[u]]
                assert len(cand) == 1, ("matching", a, b)
                fwd[u] = cand[0]
            bwd = {}
            for v in Y:
                cand = [u for u in X if u in nb[v]]
                assert len(cand) == 1, ("matching", a, b)
                bwd[v] = cand[0]
            assert all(bwd[fwd[u]] == u for u in X)
            M[(a, b)] = fwd
            M[(b, a)] = bwd
        for key in CLASSES:
            X = cls[key]
            for u in X:
                assert len([v for v in X if v in nb[u]]) == 1, ("internal matching", key)

        types = {}
        for name, walk in WALKS.items():
            types[name] = ctype(walk_perm(M, cls, walk))
        m1, m2 = M[("Vpq", "Vpqq")], M[("Vpqq", "Vppqq")]
        Bmap = {v: flip[m2[m1[v]]] for v in cls["Vpq"]}
        assert sorted(Bmap.values()) == sorted(cls["Vpq"]), "B does not map Vpq onto Vpq"
        sqp = walk_perm(M, cls, WALKS["Sq"])
        sq_b2 = all(sqp[v] == Bmap[Bmap[v]] for v in cls["Vpq"])

        def other(j, z):
            a, b = NE[j]
            assert z in (a, b)
            return b if a == z else a

        def perm_on_PT(mapping):
            assert sorted(mapping.values()) == sorted(PT), "not a permutation of P_T"
            return mapping

        rung_e = {}
        rung_f = {}
        for x in PT:
            rung_e[x] = other(M[("Fp", "Fpp")][self.far(pts["p"], x)], pts["pp"])
            rung_f[x] = other(M[("Fq", "Fqq")][self.far(pts["q"], x)], pts["qq"])
        sig_pq = {}
        for x in PT:
            w = M[("Fp", "Vpq")][self.far(pts["p"], x)]
            j2 = M[("Vpq", "Fq")][w]
            sig_pq[x] = other(j2, pts["q"])
        types["rung_e"] = ctype(perm_on_PT(rung_e))
        types["rung_f"] = ctype(perm_on_PT(rung_f))
        types["sig_pq"] = ctype(perm_on_PT(sig_pq))
        for cell, y, z in SIG_CELLS:
            sg = {}
            for x in PT:
                w = M[(FKEY[y], cell)][self.far(pts[y], x)]
                sg[x] = other(M[(cell, FKEY[z])][w], pts[z])
            types["sig_" + cell] = ctype(perm_on_PT(sg))

        lines = [s for s in range(m) if s not in (e, f)]

        def labels(pt, own):
            Y = [y for y in range(k) if y // 2 != own]
            out = []
            for s in lines:
                allmu = True
                allnu = True
                for x in (2 * s, 2 * s + 1):
                    jx = self.far(pt, x)
                    mus = [y for y in Y if self.far(pt, y) in nb[jx]]
                    nus = [z for z in Y if self.far(pt + 1, z) in nb[jx]]
                    assert len(mus) == 1 and len(nus) == 1, "star map not unique"
                    if mus[0] != (x ^ 1):
                        allmu = False
                    if (nus[0] ^ 1) != (x ^ 1):
                        allnu = False
                if allmu and allnu:
                    lab = "K"
                elif allmu:
                    lab = "A"
                elif allnu:
                    lab = "B"
                else:
                    lab = "Z"
                out.append([s, lab])
            return out

        return {"types": types, "sq_b2": bool(sq_b2),
                "lab_e": labels(pts["p"], e), "lab_f": labels(pts["q"], f)}


# ---------------------------------------------------------------- per record
def new_acc():
    return {"bases": Counter(), "empty": 0, "failures": Counter(), "checks": Counter(),
            "paired": Counter(), "ctype": Counter(), "signbits": Counter(),
            "kflag": [], "kappa_dis": [], "ab": [], "assert_fail": [], "rec_fail": []}


def process(rec, g, gi, inv, acc, fh):
    try:
        A = MethodA(rec)
        B = MethodB(rec)
    except AssertionError as ex:
        acc["rec_fail"].append([g, inv, repr(ex)[:200]])
        return
    m = A.m
    assert B.m == m
    KA = {(e, f): A.is_K(e, f) for e in range(m) for f in range(m) if e != f}
    KB = {(e, f): B.is_K(e, f) for e in range(m) for f in range(m) if e != f}
    for key in sorted(KA):
        if KA[key] != KB[key]:
            acc["kflag"].append([g, inv, key[0], key[1], KA[key], KB[key]])
    rowA = {e: sum(KA[(e, f)] for f in range(m) if f != e) for e in range(m)}
    colA = {f: sum(KA[(e, f)] for e in range(m) if e != f) for f in range(m)}
    rowB = {e: sum(KB[(e, f)] for f in range(m) if f != e) for e in range(m)}
    colB = {f: sum(KB[(e, f)] for e in range(m) if e != f) for f in range(m)}
    if rowA != rowB or colA != colB:
        acc["kappa_dis"].append([g, inv, str(rowA), str(rowB), str(colA), str(colB)])
    for (e, f) in sorted(KA):
        if not (KA[(e, f)] and KB[(e, f)]):
            continue
        if m == 2:
            acc["empty"] += 1
            continue
        try:
            RA = A.base(e, f)
        except AssertionError as ex:
            acc["assert_fail"].append([g, inv, e, f, "A", repr(ex)[:200]])
            continue
        try:
            RB = B.base(e, f)
        except AssertionError as ex:
            acc["assert_fail"].append([g, inv, e, f, "B", repr(ex)[:200]])
            continue
        FA, FB = flat(RA), flat(RB)
        dk = sorted(key for key in set(FA) | set(FB) if FA.get(key) != FB.get(key))
        if dk:
            acc["ab"].append([g, inv, e, f, dk])
        T = RA["types"]
        ke, kf, kfc = rowA[e], rowA[f], colA[f]
        facts = facts_of(T, RA["sq_b2"])
        acc["bases"][(g,)] += 1
        for name, val in facts.items():
            acc["checks"][(g, name)] += 1
            if not val:
                acc["failures"][(g, name)] += 1
        for name, t in T.items():
            if all_mult_even(t):
                acc["paired"][(g, name)] += 1
            acc["ctype"][(g, ke, kf, name, tstr(t))] += 1
        acc["signbits"][(g, ke, kf, sign_of(T["Dp"]), sign_of(T["Dq"]),
                         sign_of(T["ge"]), sign_of(T["sig_pq"]))] += 1
        out = {
            "graph": g, "inv": inv, "gi": gi, "m": m, "e": e, "f": f,
            "kappa_e": ke, "kappa_f": kf, "kappa_f_col": kfc,
            "types": {n: tstr(t) for n, t in T.items()},
            "signs": {n: sign_of(t) for n, t in T.items()},
            "lab_e": RA["lab_e"], "lab_f": RA["lab_f"],
            "n_e": sum(1 for _, lab in RA["lab_e"] if lab != "K"),
            "n_f": sum(1 for _, lab in RA["lab_f"] if lab != "K"),
            "facts": facts,
        }
        if dk:
            out["disagree"] = dk
            out["B_values"] = {key: FB.get(key) for key in dk}
        fh.write(json.dumps(out, sort_keys=True) + "\n")


def ser(counter):
    return [list(key) + [val] for key, val in sorted(counter.items())]


def main():
    t0 = time.time()
    args = sys.argv[1:]
    assert len(args) in (1, 3), "usage: h2_composites.py GRAPH [START END]"
    g = args[0]
    with open(PKL, "rb") as fh:
        data = pickle.load(fh)
    assert len(data) == 363, len(data)
    counts = Counter(c["graph"] for c in data)
    print("graphs in pickle:", dict(counts))
    if g not in counts:
        print("unknown graph:", g)
        return 2
    gidx = [i for i, c in enumerate(data) if c["graph"] == g]
    N = len(gidx)
    start, end = (0, N) if len(args) == 1 else (int(args[1]), int(args[2]))
    assert 0 <= start <= end <= N, (start, end, N)
    for name, w in WALKS.items():
        for i in range(len(w)):
            assert (w[i], w[(i + 1) % len(w)]) in M14_SET, name
    tag = re.sub(r"[^A-Za-z0-9]+", "_", g).strip("_") + f"_{start}_{end}"
    pdir = os.path.join(OUT, "pieces")
    os.makedirs(pdir, exist_ok=True)
    acc = new_acc()
    with open(os.path.join(pdir, tag + ".jsonl"), "w") as fh:
        for gi in range(start, end):
            inv = gidx[gi]
            process(data[inv], g, gi, inv, acc, fh)
            fh.flush()
    elapsed = time.time() - t0
    summ = {
        "graph": g, "start": start, "end": end, "n_in_graph": N,
        "elapsed_s": round(elapsed, 1),
        "bases": ser(acc["bases"]), "empty_PT_skipped": acc["empty"],
        "failures": ser(acc["failures"]), "checks": ser(acc["checks"]),
        "paired": ser(acc["paired"]), "ctype": ser(acc["ctype"]),
        "signbits": ser(acc["signbits"]),
        "kflag_dis": acc["kflag"], "kappa_dis": acc["kappa_dis"],
        "ab_dis": acc["ab"], "assert_fail": acc["assert_fail"], "rec_fail": acc["rec_fail"],
    }
    with open(os.path.join(pdir, tag + ".summary.json"), "w") as fh:
        json.dump(summ, fh, indent=1)

    nb = acc["bases"][(g,)]
    lines = [
        f"graph={g} records=[{start},{end}) of {N} in graph; elapsed {elapsed:.1f} s",
        f"K bases processed (A and B agree on K flag): {nb}; skipped empty P_T (m=2): {acc['empty']}",
        f"K-flag A/B disagreements: {len(acc['kflag'])}; kappa disagreements: {len(acc['kappa_dis'])}; "
        f"field A/B disagreements: {len(acc['ab'])}; assert failures: {len(acc['assert_fail'])}; "
        f"record failures: {len(acc['rec_fail'])}",
    ]
    bad = [(k_, v) for k_, v in acc["failures"].items() if v]
    lines.append("fact failures: " + ("none" if not bad else "; ".join(f"{k_[1]}={v}" for k_, v in bad)))
    lines.append("paired (bases with every cycle length even-multiplicity), per name:")
    names = list(WALKS) + ["rung_e", "rung_f", "sig_pq"] + ["sig_" + c for c, _, _ in SIG_CELLS]
    lines.append("  " + "; ".join(f"{n} {acc['paired'][(g, n)]}/{nb}" for n in names))
    sb = sorted(acc["signbits"].items())
    lines.append(f"sign bits (graph, kE, kF, s(Dp), s(Dq), s(ge), s(sig_pq)) : count; {len(sb)} keys")
    for key, val in sb[:20]:
        lines.append(f"  {key}: {val}")
    if len(sb) > 20:
        lines.append(f"  ... {len(sb) - 20} more keys in pieces/{tag}.summary.json")
    text = "\n".join(lines[:60]) + "\n"
    with open(os.path.join(pdir, tag + ".out"), "w") as fh:
        fh.write(text)
    print(text, end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
