"""Prompt 47, H1: mechanical checks of the hand facts on the K bases of the q0 control involutions.

  python3 -I -B h1_hand_facts.py                  all 363 records -> h1/h1_hand_facts.json and .out
  python3 -I -B h1_hand_facts.py GRAPH START END  records START..END-1 of GRAPH -> h1/h1_hand_facts_<graph>_<START>_<END>.json and .out

Method A: numpy on F, rebuilt by p46_screens.build (which asserts srg(n, k, 1, 2) and that t is an automorphism).
Method B: plain Python sets and dicts on NE, X and flip; it shares no code with method A.
Every check is evaluated by both methods. A check with value other than True is counted in failures_A or
failures_B. A value that differs between A and B is counted in A_B_disagreements and is not resolved.
Structural preconditions of method B are asserted. Facts are as stated in prompt 47 section 2.1.
"""
import json
import os
import pickle
import sys
from collections import Counter

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(REPO, "scripts", "z2_even_block_laws"))
from p46_screens import PKL, build  # noqa: E402

OUTDIR = "/Users/antoniomachuca/conway_scratch/letter_matchings_p47/h1"
GRAPHS = ["Paley9", "BvLS", "Gamma'", "Gamma3", "Gamma4"]
VNAMES = ["V_pq", "V_pqp", "V_ppq", "V_ppqp"]
COUNTER_NAMES = ["records", "ordered_K_bases", "empty_K_bases", "checked", "failures_A",
                 "failures_B", "A_B_disagreements", "no_cell", "class_sizes", "kappa"]


def analyse_A(rec):
    m, k, NE, nf, A, F, flip, idx = build(rec)
    Fm = np.asarray(F, dtype=np.int64)

    def adj(u, v):
        return int(Fm[u, v]) == 1

    def cnt(w, S):
        return sum(int(Fm[w, v]) for v in S)

    def fA(a, b):
        return idx[tuple(sorted((a, b)))]

    out = {}
    for e in range(m):
        for f in range(m):
            if e == f:
                continue
            p, pp, q, qp = 2 * e, 2 * e + 1, 2 * f, 2 * f + 1
            pts_c = [(p, q), (p, qp), (pp, q), (pp, qp)]
            cs = [fA(a, b) for (a, b) in pts_c]
            c1, c2, c3, c4 = cs
            isK = (adj(c1, c2) and adj(c1, c3) and adj(c4, c2) and adj(c4, c3)
                   and not adj(c1, c4) and not adj(c2, c3))
            if not isK:
                out[(e, f)] = {"isK": False}
                continue
            edges = sorted((i, j) for i in range(4) for j in range(i + 1, 4) if adj(cs[i], cs[j]))
            checks = {"assert_4cycle": edges == [(0, 1), (0, 2), (1, 3), (2, 3)]}
            if m == 2:
                out[(e, f)] = {"isK": True, "empty": True, "checks": checks}
                continue
            PT = [x for x in range(k) if x // 2 not in (e, f)]
            PTs = set(PT)
            W = [j for j in range(nf) if NE[j][0] in PTs and NE[j][1] in PTs]
            Fz = {z: [fA(z, x) for x in PT] for z in (p, pp, q, qp)}
            FS = {z: set(Fz[z]) for z in Fz}
            Vc = [[w for w in W if adj(c, w)] for c in cs]
            VS = [set(v) for v in Vc]
            sizes = {"F_p": len(FS[p]), "F_pp": len(FS[pp]), "F_q": len(FS[q]), "F_qp": len(FS[qp])}
            sizes.update({VNAMES[i]: len(VS[i]) for i in range(4)})
            allV = [v for vc in Vc for v in vc]
            checks["assert_cells_disjoint"] = len(allV) == len(set(allV))
            checks["assert_class_size"] = all(s == k - 4 for s in sizes.values())

            # (a) far neighbours of u_c = two V_K neighbours + V_c
            ok = True
            for i in range(4):
                nbr = {int(j) for j in np.nonzero(Fm[cs[i]])[0]}
                vk = {cs[j] for j in range(4) if j != i and adj(cs[i], cs[j])}
                ok &= nbr == (vk | VS[i])
            checks["a"] = bool(ok)

            # (b) at most one V_K neighbour; count vertices of W with none
            ok = True
            nocell = 0
            for w in W:
                nc = sum(int(Fm[w, c]) for c in cs)
                if nc > 1:
                    ok = False
                if nc == 0:
                    nocell += 1
            checks["b_at_most_one"] = ok

            # (c) V_c induces a perfect matching; matched vertices share no point
            ok_m = True
            ok_s = True
            for i in range(4):
                for w in Vc[i]:
                    nbs = [v for v in Vc[i] if int(Fm[w, v]) == 1]
                    if len(nbs) != 1:
                        ok_m = False
                    elif set(NE[w]) & set(NE[nbs[0]]):
                        ok_s = False
            checks["c_matching"] = ok_m
            checks["c_no_shared_point"] = ok_s

            # (d) adjacent c, d in V_K: each vertex of V_c has one neighbour in V_d
            ordered = edges + [(j, i) for (i, j) in edges]
            ok = True
            for i, j in ordered:
                for w in Vc[i]:
                    if cnt(w, Vc[j]) != 1:
                        ok = False
            checks["d"] = ok

            # (e) antipodal c, d = t c: two neighbours in V_d; t maps V_c onto V_d
            ok2 = True
            okmap = True
            okc = True
            for i, j in ((0, 3), (3, 0), (1, 2), (2, 1)):
                if flip[cs[i]] != cs[j]:
                    okc = False
                for w in Vc[i]:
                    if cnt(w, Vc[j]) != 2:
                        ok2 = False
                if {int(flip[w]) for w in Vc[i]} != VS[j]:
                    okmap = False
            checks["e_two"] = ok2
            checks["e_flip_maps_Vc_to_Vd"] = okmap
            checks["e_flip_c_is_d"] = okc

            # (f) point classes against cells
            okF0 = True
            okFV = True
            okVF = True
            for z in (p, pp, q, qp):
                for v in Fz[z]:
                    if any(int(Fm[v, cc]) for cc in cs):
                        okF0 = False
                for i in range(4):
                    want = 1 if z in pts_c[i] else 2
                    for v in Fz[z]:
                        if cnt(v, VS[i]) != want:
                            okFV = False
                    for w in Vc[i]:
                        if cnt(w, FS[z]) != want:
                            okVF = False
            checks["f_Fz_no_VK"] = okF0
            checks["f_F_to_V"] = okFV
            checks["f_V_to_F"] = okVF
            okFF = True
            for z in (p, pp):
                for w in (q, qp):
                    for v in Fz[z]:
                        if cnt(v, FS[w]) != 2:
                            okFF = False
                    for v in Fz[w]:
                        if cnt(v, FS[z]) != 2:
                            okFF = False
            checks["f_FF_two"] = okFF

            # (g) F_z induces a perfect matching
            okg = True
            for z in (p, pp, q, qp):
                for v in Fz[z]:
                    if cnt(v, FS[z]) != 1:
                        okg = False
            checks["g"] = okg

            # (h) F_p ~ F_pp and F_q ~ F_qp perfect matchings
            okh = True
            for z, w in ((p, pp), (q, qp)):
                for v in Fz[z]:
                    if cnt(v, FS[w]) != 1:
                        okh = False
                for v in Fz[w]:
                    if cnt(v, FS[z]) != 1:
                        okh = False
            checks["h"] = okh

            # (i) V_c read as point pairs is a 2-factor on P_T
            oki = True
            for i in range(4):
                pc = Counter(x for w in Vc[i] for x in NE[w])
                if set(pc) != PTs or any(pc[x] != 2 for x in PT):
                    oki = False
            checks["i"] = oki

            # (j) iota_y and iota_z are bijections V_c -> P_T
            okj = True
            for i in range(4):
                for y in pts_c[i]:
                    iota = {}
                    for w in Vc[i]:
                        xs = [x for x in PT if int(Fm[w, fA(y, x)]) == 1]
                        if len(xs) != 1:
                            okj = False
                        else:
                            iota[w] = xs[0]
                    vals = list(iota.values())
                    if len(set(vals)) != len(vals) or set(vals) != PTs or len(vals) != k - 4:
                        okj = False
            checks["j_iota_bijection"] = okj

            out[(e, f)] = {"isK": True, "empty": False, "checks": checks,
                           "nocell": nocell, "sizes": sizes}
    return out


def analyse_B(rec):
    m = int(rec["m"])
    k = 2 * m
    NE = [(int(a), int(b)) for a, b in rec["NE"]]
    nf = len(NE)
    Xl = [[int(v) for v in row] for row in rec["X"]]
    flip = [int(v) for v in rec["flip"]]
    assert nf == 2 * m * (m - 1) and len(Xl) == nf and len(flip) == nf
    pidx = {}
    for j, (a, b) in enumerate(NE):
        assert a // 2 != b // 2
        pidx[frozenset((a, b))] = j
    assert len(pidx) == nf
    nb = [set() for _ in range(nf)]
    for i in range(nf):
        assert Xl[i][i] == 0
        for j in range(nf):
            if Xl[i][j]:
                assert Xl[j][i] == 1
                nb[i].add(j)
    inc = set()
    for j, (a, b) in enumerate(NE):
        inc.add((a, j))
        inc.add((b, j))
    for j in range(nf):
        pts = {x for x in range(k) if (x, j) in inc}
        assert len(pts) == 2 and pts == set(NE[j])

    def adj(u, v):
        return v in nb[u]

    def fB(a, b):
        return pidx[frozenset((a, b))]

    out = {}
    for e in range(m):
        for f in range(m):
            if e == f:
                continue
            p, pp, q, qp = 2 * e, 2 * e + 1, 2 * f, 2 * f + 1
            pts_c = [(p, q), (p, qp), (pp, q), (pp, qp)]
            cs = [fB(a, b) for (a, b) in pts_c]
            c1, c2, c3, c4 = cs
            isK = (adj(c1, c2) and adj(c1, c3) and adj(c4, c2) and adj(c4, c3)
                   and not adj(c1, c4) and not adj(c2, c3))
            if not isK:
                out[(e, f)] = {"isK": False}
                continue
            pairs = sorted((i, j) for i in range(4) for j in range(i + 1, 4) if adj(cs[i], cs[j]))
            checks = {"assert_4cycle": pairs == [(0, 1), (0, 2), (1, 3), (2, 3)]}
            if m == 2:
                out[(e, f)] = {"isK": True, "empty": True, "checks": checks}
                continue
            PTl = [x for x in range(k) if x // 2 not in (e, f)]
            PT = set(PTl)
            W = {j for j in range(nf) if set(NE[j]) <= PT}
            Fz = {z: {fB(z, x) for x in PTl} for z in (p, pp, q, qp)}
            Vc = [{w for w in W if adj(c, w)} for c in cs]
            CS = set(cs)
            sizes = {"F_p": len(Fz[p]), "F_pp": len(Fz[pp]), "F_q": len(Fz[q]), "F_qp": len(Fz[qp])}
            sizes.update({VNAMES[i]: len(Vc[i]) for i in range(4)})
            checks["assert_cells_disjoint"] = sum(len(v) for v in Vc) == len(set().union(*Vc))
            checks["assert_class_size"] = all(s == k - 4 for s in sizes.values())

            # (a)
            ok = True
            for i in range(4):
                vk = {cs[j] for j in range(4) if j != i and adj(cs[i], cs[j])}
                ok = ok and (nb[cs[i]] == vk | Vc[i])
            checks["a"] = ok

            # (b)
            ok = True
            nocell = 0
            for w in W:
                nc = len(nb[w] & CS)
                if nc > 1:
                    ok = False
                if nc == 0:
                    nocell += 1
            checks["b_at_most_one"] = ok

            # (c)
            ok_m = True
            ok_s = True
            for i in range(4):
                for w in Vc[i]:
                    inner = nb[w] & Vc[i]
                    if len(inner) != 1:
                        ok_m = False
                    else:
                        v = next(iter(inner))
                        if set(NE[w]) & set(NE[v]):
                            ok_s = False
            checks["c_matching"] = ok_m
            checks["c_no_shared_point"] = ok_s

            # (d)
            ordered = list(pairs) + [(j, i) for (i, j) in pairs]
            ok = True
            for i, j in ordered:
                for w in Vc[i]:
                    if len(nb[w] & Vc[j]) != 1:
                        ok = False
            checks["d"] = ok

            # (e)
            ok2 = True
            okmap = True
            okc = True
            for i, j in ((0, 3), (3, 0), (1, 2), (2, 1)):
                if flip[cs[i]] != cs[j]:
                    okc = False
                for w in Vc[i]:
                    if len(nb[w] & Vc[j]) != 2:
                        ok2 = False
                if {flip[w] for w in Vc[i]} != Vc[j]:
                    okmap = False
            checks["e_two"] = ok2
            checks["e_flip_maps_Vc_to_Vd"] = okmap
            checks["e_flip_c_is_d"] = okc

            # (f)
            okF0 = True
            okFV = True
            okVF = True
            for z in (p, pp, q, qp):
                for v in Fz[z]:
                    if nb[v] & CS:
                        okF0 = False
                for i in range(4):
                    want = 1 if z in pts_c[i] else 2
                    for v in Fz[z]:
                        if len(nb[v] & Vc[i]) != want:
                            okFV = False
                    for w in Vc[i]:
                        if len(nb[w] & Fz[z]) != want:
                            okVF = False
            checks["f_Fz_no_VK"] = okF0
            checks["f_F_to_V"] = okFV
            checks["f_V_to_F"] = okVF
            okFF = True
            for z in (p, pp):
                for w in (q, qp):
                    for v in Fz[z]:
                        if len(nb[v] & Fz[w]) != 2:
                            okFF = False
                    for v in Fz[w]:
                        if len(nb[v] & Fz[z]) != 2:
                            okFF = False
            checks["f_FF_two"] = okFF

            # (g)
            okg = True
            for z in (p, pp, q, qp):
                for v in Fz[z]:
                    if len(nb[v] & Fz[z]) != 1:
                        okg = False
            checks["g"] = okg

            # (h)
            okh = True
            for z, w in ((p, pp), (q, qp)):
                for v in Fz[z]:
                    if len(nb[v] & Fz[w]) != 1:
                        okh = False
                for v in Fz[w]:
                    if len(nb[v] & Fz[z]) != 1:
                        okh = False
            checks["h"] = okh

            # (i)
            oki = True
            for i in range(4):
                pc = Counter()
                for w in Vc[i]:
                    for x in NE[w]:
                        pc[x] += 1
                if set(pc) != PT or any(pc[x] != 2 for x in PTl):
                    oki = False
            checks["i"] = oki

            # (j)
            okj = True
            for i in range(4):
                for y in pts_c[i]:
                    iota = {}
                    for w in Vc[i]:
                        xs = [x for x in PTl if fB(y, x) in nb[w]]
                        if len(xs) != 1:
                            okj = False
                        else:
                            iota[w] = xs[0]
                    vals = list(iota.values())
                    if len(set(vals)) != len(vals) or set(vals) != PT or len(vals) != k - 4:
                        okj = False
            checks["j_iota_bijection"] = okj

            out[(e, f)] = {"isK": True, "empty": False, "checks": checks,
                           "nocell": nocell, "sizes": sizes}
    return out


def summary_lines(S, tag):
    graphs = [g for g in GRAPHS if g in S["records"]]

    def tot(name, g):
        return sum(v for kk, v in S[name].items() if kk.rsplit("|", 1)[-1] == g)

    L = [f"H1 hand facts{tag}: involutions={sum(S['records'].values())}"]
    for g in graphs:
        L.append(f"{g}: involutions={S['records'][g]} ordered_K={tot('ordered_K_bases', g)} "
                 f"empty={tot('empty_K_bases', g)} checks={tot('checked', g)} "
                 f"failA={tot('failures_A', g)} failB={tot('failures_B', g)} "
                 f"A_B_disagree={tot('A_B_disagreements', g)}")
        kv = sorted((kk.split("|")[1], v) for kk, v in S["kappa"].items() if kk.split("|")[0] == g)
        L.append(f"  kappa (value: count over e): {dict(kv)}")
        nc = sorted((kk.split("|")[1], v) for kk, v in S["no_cell"].items() if kk.split("|")[0] == g)
        L.append(f"  no-cell (vertices of W in no cell: bases): {dict(nc)}")
        sz = Counter()
        for kk, v in S["class_sizes"].items():
            gg, _cls, s = kk.split("|")
            if gg == g:
                sz[s] += v
        L.append(f"  class sizes (size: class instances): {dict(sorted(sz.items()))}")
    fk = sorted(set(S["failures_A"]) | set(S["failures_B"]))
    L.append("failures: none" if not fk else "failures:")
    for kk in fk:
        L.append(f"  {kk}: A={S['failures_A'][kk]} B={S['failures_B'][kk]}")
    L.append(f"A-B disagreements: {sum(S['A_B_disagreements'].values())}")
    for kk, v in sorted(S["A_B_disagreements"].items()):
        L.append(f"  {kk}: {v}")
    if len(L) > 40:
        L = L[:39] + [f"... truncated ({len(L) - 39} more lines)"]
    return L


def main(argv):
    graph = argv[0] if argv else None
    if graph is not None:
        assert graph in GRAPHS, graph
    lo = int(argv[1]) if len(argv) > 1 else 0
    hi_arg = int(argv[2]) if len(argv) > 2 else None
    data = pickle.load(open(PKL, "rb"))
    assert len(data) == 363
    totals = Counter(c["graph"] for c in data)
    if graph is None:
        recs = data
        tag = ""
        sl = {"graph": None, "graph_totals": dict(totals)}
    else:
        sub = [c for c in data if c["graph"] == graph]
        hi = len(sub) if hi_arg is None else hi_arg
        recs = sub[lo:hi]
        tag = "_" + graph.replace("'", "prime") + f"_{lo}_{hi}"
        sl = {"graph": graph, "start": lo, "end": hi, "graph_total": len(sub)}
    os.makedirs(OUTDIR, exist_ok=True)

    S = {name: Counter() for name in COUNTER_NAMES}
    examples = []

    def disagree(key, g, idx_r, e, f, va, vb):
        S["A_B_disagreements"][f"{key}|{g}"] += 1
        if len(examples) < 20:
            examples.append({"key": key, "graph": g, "record_index": idx_r, "e": e, "f": f,
                             "A": str(va), "B": str(vb)})

    for idx_r, c in enumerate(recs):
        g = c["graph"]
        m = int(c["m"])
        S["records"][g] += 1
        RA = analyse_A(c)
        RB = analyse_B(c)
        for e in range(m):
            for f in range(m):
                if e == f:
                    continue
                a, b = RA[(e, f)], RB[(e, f)]
                if a["isK"] != b["isK"]:
                    disagree("isK", g, idx_r, e, f, a["isK"], b["isK"])
                if not a["isK"]:
                    continue
                S["ordered_K_bases"][g] += 1
                if a.get("empty"):
                    S["empty_K_bases"][g] += 1
                for name in sorted(set(a["checks"]) | set(b["checks"])):
                    va = a["checks"].get(name)
                    vb = b["checks"].get(name)
                    key = f"{name}|{g}"
                    S["checked"][key] += 1
                    if va is not True:
                        S["failures_A"][key] += 1
                    if vb is not True:
                        S["failures_B"][key] += 1
                    if va != vb:
                        disagree(name, g, idx_r, e, f, va, vb)
                if a.get("empty"):
                    continue
                S["no_cell"][f"{g}|{a['nocell']}"] += 1
                if a["nocell"] != b["nocell"]:
                    disagree("nocell", g, idx_r, e, f, a["nocell"], b["nocell"])
                for cls, sz in sorted(a["sizes"].items()):
                    S["class_sizes"][f"{g}|{cls}|{sz}"] += 1
                    if sz != b["sizes"][cls]:
                        disagree("sizes", g, idx_r, e, f, sz, b["sizes"][cls])
        for e in range(m):
            ka = sum(1 for f in range(m) if f != e and RA[(e, f)]["isK"])
            kb = sum(1 for f in range(m) if f != e and RB[(e, f)]["isK"])
            S["kappa"][f"{g}|{ka}"] += 1
            if ka != kb:
                disagree("kappa", g, idx_r, e, -1, ka, kb)

    res = {"pkl": PKL, "slice": sl, "records": len(recs),
           "counters": {name: dict(S[name]) for name in COUNTER_NAMES}, "examples": examples}
    with open(os.path.join(OUTDIR, f"h1_hand_facts{tag}.json"), "w") as fh:
        json.dump(res, fh, indent=1, sort_keys=True)
    L = summary_lines(S, tag)
    with open(os.path.join(OUTDIR, f"h1_hand_facts{tag}.out"), "w") as fh:
        fh.write("\n".join(L) + "\n")
    print("\n".join(L))


if __name__ == "__main__":
    main(sys.argv[1:])
