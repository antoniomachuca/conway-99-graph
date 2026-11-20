"""Prompt 47, lead 1, C-L1b: identities between cell matchings and star maps (EXPLORED, 2026-11-06).

  python3 -I -B identity_screen.py [BVLS_MAX [OUTDIR]]

Definitions: S/candidates.md, C-L1b.  At every ordered K base (e, f) of every control involution
(BvLS: the first BVLS_MAX involutions, default 10; every base is K there), in e-side coordinates on
P_T (F_z by its second point, V_pq and V_pq' by iota_p, V_p'q and V_p'q' by iota_p'):
  generators: tau, mu_p, nu_p, mu_q, nu_q, pi_c (internal matching of V_c), sigma_c (4 cells each);
  targets:    A1 = V_pq -> V_pq', A2 = V_p'q -> V_p'q', B1 = V_pq -> V_p'q, B2 = V_pq' -> V_p'q'.
Identities: I1 target = word of length <= 2 (word (g, h) = g o h); I2 target commutes with g;
I3 target o g o target^-1 = g'; I4 sigma_c = word of length <= 2 in tau, mu_p, nu_p, mu_q, nu_q.
Method A: numpy (p46_screens.build, matrix lookups, array composition).
Method B: plain Python (lists from NE and X, tuple composition).  Generators and targets are
asserted equal; identity counts are computed by each method and asserted equal.
Writes OUTDIR/identity_screen.json; prints the identities that hold at every base of a graph.
"""
import json
import os
import pickle
import sys
from collections import Counter, defaultdict

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "z2_even_block_laws"))
from p46_screens import PKL, build  # noqa: E402

BVLS_MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10
OUT = sys.argv[2] if len(sys.argv) > 2 else "/Users/antoniomachuca/conway_scratch/letter_matchings_p47/ident"
GEN = ["tau", "mu_p", "nu_p", "mu_q", "nu_q", "pi_pq", "pi_pq'", "pi_p'q", "pi_p'q'",
       "sg_pq", "sg_pq'", "sg_p'q", "sg_p'q'"]
STAR = ["tau", "mu_p", "nu_p", "mu_q", "nu_q"]
TGT = ["A1", "A2", "B1", "B2"]
SIG = ["sg_pq", "sg_pq'", "sg_p'q", "sg_p'q'"]


def cells_of(e, f):
    p, pp, q, qp = 2 * e, 2 * e + 1, 2 * f, 2 * f + 1
    # name -> (e-side point y, f-side point z)
    return {"pq": (p, q), "pq'": (p, qp), "p'q": (pp, q), "p'q'": (pp, qp)}


# ---------------- method A ----------------
def data_A(c):
    m, k, NE, nf, A, F, flip, idx = build(c)
    out = []
    for e in range(m):
        for f in range(m):
            if e == f:
                continue
            p, pp, q, qp = 2 * e, 2 * e + 1, 2 * f, 2 * f + 1
            fv = lambda x, y: idx[(min(x, y), max(x, y))]  # noqa: E731
            u = {nm: fv(y, z) for nm, (y, z) in cells_of(e, f).items()}
            if not (F[u["pq"], u["pq'"]] and F[u["pq"], u["p'q"]] and F[u["p'q'"], u["pq'"]]
                    and F[u["p'q'"], u["p'q"]] and not F[u["pq"], u["p'q'"]] and not F[u["pq'"], u["p'q"]]):
                continue
            PT = [x for x in range(k) if x // 2 not in (e, f)]
            if not PT:
                continue
            pos = {x: i for i, x in enumerate(PT)}
            PTs = set(PT)
            W = np.array([j for j, (x, y) in enumerate(NE) if x in PTs and y in PTs])
            cell = {nm: W[F[W, u[nm]] == 1] for nm in u}
            assert all(len(v) == k - 4 for v in cell.values())

            def star(z, zz, twist):
                arr = np.zeros(len(PT), dtype=np.int64)
                rowsrc = np.array([fv(z, x) for x in PT])
                tgt = np.array([fv(zz, (x ^ 1) if twist else x) for x in PT])
                sub = F[np.ix_(rowsrc, tgt)]
                assert (sub.sum(axis=1) == 1).all()
                arr[:] = sub.argmax(axis=1)
                return arr

            def iota(nm, y):
                rows = np.array([fv(y, x) for x in PT])
                sub = F[np.ix_(cell[nm], rows)]
                assert (sub.sum(axis=1) == 1).all()
                return sub.argmax(axis=1)  # position in PT of iota(w) for w in cell order

            g = {"tau": np.array([pos[x ^ 1] for x in PT]),
                 "mu_p": star(p, p, False), "nu_p": star(p, pp, True),
                 "mu_q": star(q, q, False), "nu_q": star(q, qp, True)}
            io_e, io_f = {}, {}
            for nm, (y, z) in cells_of(e, f).items():
                io_e[nm], io_f[nm] = iota(nm, y), iota(nm, z)
                inv = np.empty_like(io_e[nm])
                inv[io_e[nm]] = np.arange(len(PT))
                sub = F[np.ix_(cell[nm], cell[nm])]
                assert (sub.sum(axis=1) == 1).all()
                part = sub.argmax(axis=1)
                g["pi_" + nm] = io_e[nm][part[inv]]
                g["sg_" + nm] = io_f[nm][inv]

            def cm(n1, n2):
                sub = F[np.ix_(cell[n1], cell[n2])]
                assert (sub.sum(axis=1) == 1).all() and (sub.sum(axis=0) == 1).all()
                mm = sub.argmax(axis=1)
                inv = np.empty_like(io_e[n1])
                inv[io_e[n1]] = np.arange(len(PT))
                return io_e[n2][mm[inv]]

            tg = {"A1": cm("pq", "pq'"), "A2": cm("p'q", "p'q'"), "B1": cm("pq", "p'q"), "B2": cm("pq'", "p'q'")}
            out.append(((e, f), g, tg))
    return out


def count_A(g, tg):
    hold = set()
    words = {(): np.arange(len(g["tau"]))}
    for a in GEN:
        words[(a,)] = g[a]
        for b in GEN:
            words[(a, b)] = g[a][g[b]]
    for t in TGT:
        T = tg[t]
        Ti = np.empty_like(T)
        Ti[T] = np.arange(len(T))
        for w, P in words.items():
            if np.array_equal(T, P):
                hold.add(("I1", t, w))
        for a in GEN:
            if np.array_equal(T[g[a]], g[a][T]):
                hold.add(("I2", t, a))
            conj = T[g[a][Ti]]
            for b in GEN:
                if np.array_equal(conj, g[b]):
                    hold.add(("I3", t, a, b))
    for s in SIG:
        S = g[s]
        if np.array_equal(S, np.arange(len(S))):
            hold.add(("I4", s, ()))
        for a in STAR:
            if np.array_equal(S, g[a]):
                hold.add(("I4", s, (a,)))
            for b in STAR:
                if np.array_equal(S, g[a][g[b]]):
                    hold.add(("I4", s, (a, b)))
    return hold


# ---------------- method B ----------------
def data_B(c):
    m = int(c["m"])
    k = 2 * m
    NE = [tuple(int(v) for v in pq) for pq in c["NE"]]
    X = c["X"].tolist()
    flip = [int(v) for v in c["flip"]]
    ix = {}
    for j, (x, y) in enumerate(NE):
        ix[frozenset((x, y))] = j
    nb = [set(i for i, v in enumerate(row) if v) for row in X]
    out = []
    for e in range(m):
        for f in range(m):
            if e == f:
                continue
            p, pp, q, qp = 2 * e, 2 * e + 1, 2 * f, 2 * f + 1
            fv = lambda x, y: ix[frozenset((x, y))]  # noqa: E731
            u = {nm: fv(y, z) for nm, (y, z) in cells_of(e, f).items()}
            K = (u["pq'"] in nb[u["pq"]] and u["p'q"] in nb[u["pq"]] and u["pq'"] in nb[u["p'q'"]]
                 and u["p'q"] in nb[u["p'q'"]] and u["p'q'"] not in nb[u["pq"]] and u["p'q"] not in nb[u["pq'"]])
            if not K:
                continue
            PT = [x for x in range(k) if x // 2 not in (e, f)]
            if not PT:
                continue
            pos = {x: i for i, x in enumerate(PT)}
            PTs = set(PT)
            Wl = [j for j, (x, y) in enumerate(NE) if x in PTs and y in PTs]
            cell = {nm: [j for j in Wl if u[nm] in nb[j]] for nm in u}

            def star(z, zz, twist):
                res = []
                for x in PT:
                    hits = [y for y in PT if fv(zz, (y ^ 1) if twist else y) in nb[fv(z, x)]]
                    assert len(hits) == 1
                    res.append(pos[hits[0]])
                return tuple(res)

            def iota(nm, y):
                d = {}
                for w in cell[nm]:
                    hits = [x for x in PT if fv(y, x) in nb[w]]
                    assert len(hits) == 1
                    d[w] = hits[0]
                assert sorted(d.values()) == PT
                return d

            g = {"tau": tuple(pos[x ^ 1] for x in PT),
                 "mu_p": star(p, p, False), "nu_p": star(p, pp, True),
                 "mu_q": star(q, q, False), "nu_q": star(q, qp, True)}
            io_e = {}
            for nm, (y, z) in cells_of(e, f).items():
                ie, iz = iota(nm, y), iota(nm, z)
                io_e[nm] = ie
                back = {ie[w]: w for w in ie}
                pim, sgm = [], []
                for x in PT:
                    w = back[x]
                    (w2,) = [v for v in cell[nm] if v in nb[w]]
                    pim.append(pos[ie[w2]])
                    sgm.append(pos[iz[w]])
                g["pi_" + nm], g["sg_" + nm] = tuple(pim), tuple(sgm)

            def cm(n1, n2):
                back = {io_e[n1][w]: w for w in io_e[n1]}
                res = []
                for x in PT:
                    (w2,) = [v for v in cell[n2] if v in nb[back[x]]]
                    res.append(pos[io_e[n2][w2]])
                return tuple(res)

            tg = {"A1": cm("pq", "pq'"), "A2": cm("p'q", "p'q'"), "B1": cm("pq", "p'q"), "B2": cm("pq'", "p'q'")}
            out.append(((e, f), g, tg))
    return out


def comp(a, b):
    return tuple(a[i] for i in b)


def count_B(g, tg):
    hold = set()
    n = len(g["tau"])
    ident = tuple(range(n))
    wl = {}
    wl.setdefault(ident, []).append(())
    for a in GEN:
        wl.setdefault(g[a], []).append((a,))
        for b in GEN:
            wl.setdefault(comp(g[a], g[b]), []).append((a, b))
    gl = {}
    for a in GEN:
        gl.setdefault(g[a], []).append(a)
    for t in TGT:
        T = tg[t]
        Ti = [0] * n
        for i, v in enumerate(T):
            Ti[v] = i
        Ti = tuple(Ti)
        for w in wl.get(T, []):
            hold.add(("I1", t, w))
        for a in GEN:
            if comp(T, g[a]) == comp(g[a], T):
                hold.add(("I2", t, a))
            conj = comp(T, comp(g[a], Ti))
            for b in gl.get(conj, []):
                hold.add(("I3", t, a, b))
    for s in SIG:
        S = g[s]
        if S == ident:
            hold.add(("I4", s, ()))
        for a in STAR:
            if S == g[a]:
                hold.add(("I4", s, (a,)))
            for b in STAR:
                if S == comp(g[a], g[b]):
                    hold.add(("I4", s, (a, b)))
    return hold


def main():
    os.makedirs(OUT, exist_ok=True)
    data = pickle.load(open(PKL, "rb"))
    nb_bases = Counter()
    holdA, holdB = defaultdict(Counter), defaultdict(Counter)
    seen = Counter()
    mism = 0
    for c in data:
        gname = c["graph"]
        seen[gname] += 1
        if gname == "BvLS" and seen[gname] > BVLS_MAX:
            continue
        if int(c["m"]) < 3:
            continue
        DA, DB = data_A(c), data_B(c)
        assert [d[0] for d in DA] == [d[0] for d in DB]
        for (ef, gA, tA), (_, gB, tB) in zip(DA, DB):
            for nm in GEN:
                if tuple(int(v) for v in gA[nm]) != gB[nm]:
                    mism += 1
            for nm in TGT:
                if tuple(int(v) for v in tA[nm]) != tB[nm]:
                    mism += 1
            nb_bases[gname] += 1
            for h in count_A(gA, tA):
                holdA[gname][h] += 1
            for h in count_B(gB, tB):
                holdB[gname][h] += 1
    assert holdA == holdB, "identity counts differ between methods"
    print("bases:", dict(nb_bases), "generator/target A-B mismatches:", mism)
    allg = [gname for gname in ("Gamma'", "Gamma3", "Gamma4") if nb_bases[gname]]
    univ = None
    for gname in nb_bases:
        full = {h for h, v in holdA[gname].items() if v == nb_bases[gname]}
        print(f"{gname}: identities holding at all {nb_bases[gname]} bases: {len(full)}")
        if gname in allg:
            univ = full if univ is None else univ & full
    print("identities holding at every base of Gamma', Gamma3 and Gamma4:", len(univ))
    for h in sorted(univ, key=str):
        print("  ", h)
    best = Counter()
    for gname in allg:
        for h, v in holdA[gname].items():
            if h[0] in ("I1", "I2", "I3") and any(x in ("mu_p", "nu_p") for x in h[2:] if isinstance(x, str)) or \
               (h[0] == "I1" and any(x in ("mu_p", "nu_p") for x in h[2])):
                best[h] += v
    tot = sum(nb_bases[gname] for gname in allg)
    print(f"top identities tying a target to mu_p or nu_p (bases out of {tot}, three graphs):")
    for h, v in best.most_common(8):
        print("  ", h, v)
    json.dump({"bases": dict(nb_bases), "mismatch": mism,
               "hold": {gname: {str(h): v for h, v in holdA[gname].items()} for gname in holdA},
               "universal": sorted(str(h) for h in univ)},
              open(os.path.join(OUT, "identity_screen.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
