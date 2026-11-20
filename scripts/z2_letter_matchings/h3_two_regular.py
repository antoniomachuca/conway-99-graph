"""Prompt 47, step H3: two-regular class-pair structure at K bases (EXPLORED tool, 2026-11-06).

  python3 -I -B scripts/z2_letter_matchings/h3_two_regular.py GRAPH            # count only
  python3 -I -B scripts/z2_letter_matchings/h3_two_regular.py GRAPH START END   # records START..END-1

Method A (numpy; uses p46_screens.build) and method B (plain Python: own adjacency
sets, own pair index, own cycle walks) run on every record and share no code.
Disagreements are recorded, not resolved.  Output for one piece:
  OUTDIR/pieces/<graph>_<START>_<END>.jsonl        one line per (record, K base)
  OUTDIR/pieces/<graph>_<START>_<END>.summary.json per-record counts and flags
Merged by h3_merge.py.

Naming: Fp = F_p, Fpp = F_p', Fq = F_q, Fqq = F_q'; Vpq = V(u_pq), Vpqq = V(u_pq'),
Vppq = V(u_p'q), Vppqq = V(u_p'q').  Labels at a line L: 'K' (mu and nu both give the
twin for both points of the line), 'A' (mu only), 'B' (nu only), 'Z' (neither).
"""
import json
import os
import pickle
import sys
import time
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.join(os.getcwd(), "scripts", "z2_even_block_laws"))
from p46_screens import build  # noqa: E402

PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"
OUTDIR = "/Users/antoniomachuca/conway_scratch/letter_matchings_p47/h3"
PIECES = os.path.join(OUTDIR, "pieces")

PAIRS = [
    ("Fp-Vppq", "Fp", "Vppq"),
    ("Fp-Vppqq", "Fp", "Vppqq"),
    ("Fpp-Vpq", "Fpp", "Vpq"),
    ("Fpp-Vpqq", "Fpp", "Vpqq"),
    ("Fq-Vpqq", "Fq", "Vpqq"),
    ("Fq-Vppqq", "Fq", "Vppqq"),
    ("Fqq-Vpq", "Fqq", "Vpq"),
    ("Fqq-Vppq", "Fqq", "Vppq"),
    ("Fp-Fq", "Fp", "Fq"),
    ("Fp-Fqq", "Fp", "Fqq"),
    ("Fpp-Fq", "Fpp", "Fq"),
    ("Fpp-Fqq", "Fpp", "Fqq"),
    ("Vpq-Vppqq", "Vpq", "Vppqq"),
    ("Vpqq-Vppq", "Vpqq", "Vppq"),
]
ANTI = ("Vpq-Vppqq", "Vpqq-Vppq")
# quotient: (cell c, antipodal partner cell, pair name)
QSPEC = [("Vpq", "Vppqq", "Vpq-Vppqq"), ("Vpqq", "Vppq", "Vpqq-Vppq")]


def run_A(rec):
    m, k, NE, nf, _Afull, F, flip, idx = build(rec)

    def fv(y, z):
        return idx[tuple(sorted((int(y), int(z))))]

    def adj(i, j):
        return F[i, j] != 0

    def is_base(e, f):
        p, pp, q, qq = 2 * e, 2 * e + 1, 2 * f, 2 * f + 1
        a, b, c, d = fv(p, q), fv(p, qq), fv(pp, q), fv(pp, qq)
        return (adj(a, b) and adj(a, c) and adj(d, b) and adj(d, c)
                and not adj(a, d) and not adj(b, c))

    def bip(Xc, Yc):
        Xa = np.array(Xc, dtype=np.int64)
        Ya = np.array(Yc, dtype=np.int64)
        nb, twice = {}, 0
        for v in Xc:
            nb[v] = [int(w) for w in Ya[F[v, Ya] != 0]]
            twice += int(np.count_nonzero(F[v, Xa]))
        for v in Yc:
            nb[v] = [int(w) for w in Xa[F[v, Xa] != 0]]
            twice += int(np.count_nonzero(F[v, Ya]))
        ok = all(len(nb[v]) == 2 for v in nb)
        comps = []
        if ok:
            seen = set()
            for s in list(Xc) + list(Yc):
                if s in seen:
                    continue
                comp, st = {s}, [s]
                seen.add(s)
                while st:
                    v = st.pop()
                    for w in nb[v]:
                        if w not in seen:
                            seen.add(w)
                            comp.add(w)
                            st.append(w)
                comps.append(frozenset(comp))
        return ok, nb, comps, twice // 2

    def base_A(e, f, PT):
        fails = []

        def chk(cond, msg):
            if not cond:
                fails.append(msg)
            return bool(cond)

        p, pp, q, qq = 2 * e, 2 * e + 1, 2 * f, 2 * f + 1
        cv = {"pq": fv(p, q), "pqq": fv(p, qq), "ppq": fv(pp, q), "ppqq": fv(pp, qq)}
        zs = {"Fp": p, "Fpp": pp, "Fq": q, "Fqq": qq}
        cls = {nm: sorted(fv(z, x) for x in PT) for nm, z in zs.items()}
        W = sorted(fv(x, y) for i, x in enumerate(PT) for y in PT[i + 1:] if x // 2 != y // 2)
        Vc = {c: sorted(w for w in W if adj(w, cv[c])) for c in cv}
        allv = [v for c in Vc for v in Vc[c]]
        chk(len(allv) == len(set(allv)), "cells not pairwise disjoint")
        for nm in cls:
            chk(len(cls[nm]) == len(PT), f"class {nm} size")
        for c in Vc:
            chk(len(Vc[c]) == len(PT), f"cell {c} size")
        cls.update({"Vpq": Vc["pq"], "Vpqq": Vc["pqq"], "Vppq": Vc["ppq"], "Vppqq": Vc["ppqq"]})

        pairs, nbs = {}, {}
        for name, X, Y in PAIRS:
            ok, nb, comps, within = bip(cls[X], cls[Y])
            chk(ok, f"{name}: not 2-regular")
            inv = None
            if name in ANTI:
                chk({flip[v] for v in cls[X]} == set(cls[Y]), f"{name}: t does not map {X} onto {Y}")
                chk(all(adj(flip[v], flip[w]) for v in nb for w in nb[v]), f"{name}: t not an edge map")
                if ok:
                    invc = [c for c in comps if frozenset(flip[v] for v in c) == c]
                    inv = [len(invc), sorted(len(c) for c in invc)]
            pairs[name] = [ok, sorted(len(c) for c in comps) if ok else None, within, inv]
            nbs[name] = nb

        def labels(L):
            p0, p1 = 2 * L, 2 * L + 1
            Y = [y for y in range(k) if y // 2 != L]
            fy0 = np.array([fv(p0, y) for y in Y], dtype=np.int64)
            fy1 = np.array([fv(p1, y ^ 1) for y in Y], dtype=np.int64)
            mu, nu = {}, {}
            for x in PT:
                ux = fv(p0, x)
                ys = [Y[i] for i in np.nonzero(F[ux, fy0])[0]]
                chk(len(ys) == 1, f"mu at line {L}, point {x}: {len(ys)} neighbours")
                mu[x] = ys[0] if len(ys) == 1 else None
                zz = [Y[i] for i in np.nonzero(F[ux, fy1])[0]]
                chk(len(zz) == 1, f"nu at line {L}, point {x}: {len(zz)} neighbours")
                nu[x] = zz[0] if len(zz) == 1 else None
            lab = {}
            for s in range(m):
                if s in (e, f):
                    continue
                pts = (2 * s, 2 * s + 1)
                cA = all(mu[x] == (x ^ 1) for x in pts)
                cB = all(nu[x] == (x ^ 1) for x in pts)
                lab[s] = "K" if (cA and cB) else "A" if cA else "B" if cB else "Z"
            return lab

        labE, labF = labels(e), labels(f)

        Qres = {}
        for cname, Yn, pname in QSPEC:
            X = cls[cname]
            nb = nbs[pname]
            io = {}
            for w in X:
                xs = [x for x in PT if adj(w, fv(p, x))]
                if chk(len(xs) == 1, f"iota {cname}: vertex {w}: {len(xs)} points"):
                    io[w] = xs[0]
            chk(len(io) == len(X) and sorted(io.values()) == sorted(PT),
                f"iota {cname} not bijective onto P_T")
            Xset = set(X)
            complete, edges = True, []
            for w in X:
                for w2 in nb[w]:
                    fl = flip[w2]
                    chk(fl in Xset, f"flip of {Yn} vertex {w2} not in {cname}")
                    if w in io and fl in io:
                        edges.append((io[w], io[fl]))
                    else:
                        complete = False
            deg = Counter()
            for x, y in edges:
                deg[x] += 1
                deg[y] += 1
            regular = complete and len(edges) == 2 * len(X) and all(deg[x] == 2 for x in PT)
            chk(regular, f"Q {cname} not 2-regular")
            if not complete:
                Qres[cname] = None
                continue
            degs = [[d, c] for d, c in sorted(Counter(deg[x] for x in PT).items())]
            adjl = {x: [] for x in PT}
            for x, y in edges:
                adjl[x].append(y)
                adjl[y].append(x)
            seen, sizes = set(), []
            for s in PT:
                if s in seen:
                    continue
                comp, st = {s}, [s]
                seen.add(s)
                while st:
                    v = st.pop()
                    for w in adjl[v]:
                        if w not in seen:
                            seen.add(w)
                            comp.add(w)
                            st.append(w)
                sizes.append(len(comp))
            twins = [x for x, y in edges if y == x ^ 1]
            Qres[cname] = [sorted(sizes), sum(1 for z in sizes if z % 2), len(twins),
                           sorted(labE[x // 2] for x in twins), degs]

        return {
            "PT": len(PT), "W": len(W), "pairs": pairs, "Q": Qres,
            "lab_e": [[s, labE[s]] for s in sorted(labE)],
            "n_e": sum(1 for s in labE if labE[s] != "K"),
            "cnt_e": [[l, c] for l, c in sorted(Counter(labE.values()).items())],
            "lab_f": [[s, labF[s]] for s in sorted(labF)],
            "n_f": sum(1 for s in labF if labF[s] != "K"),
            "cnt_f": [[l, c] for l, c in sorted(Counter(labF.values()).items())],
            "fails": fails,
        }

    bases = [(e, f) for e in range(m) for f in range(m) if e != f and is_base(e, f)]
    first = Counter(e for e, _ in bases)
    per, skipped = {}, 0
    for e, f in bases:
        PT = [x for x in range(k) if x // 2 not in (e, f)]
        if not PT:
            skipped += 1
            continue
        try:
            res = base_A(e, f, PT)
        except Exception as ex:  # recorded as a disagreement if B does not fail alike
            res = {"error": repr(ex)}
        res["kappa_e"] = first[e]
        res["kappa_f"] = first[f]
        per[f"{e},{f}"] = res
    return {"bases": [f"{e},{f}" for e, f in bases], "skipped": skipped, "per": per, "fails": []}


def run_B(rec):
    m = int(rec["m"])
    k = 2 * m
    NE = [(int(a), int(b)) for a, b in rec["NE"]]
    nf = len(NE)
    Xl = np.asarray(rec["X"]).tolist()
    flip = [int(v) for v in rec["flip"]]
    rfails = []
    if any(Xl[j][i] != Xl[i][j] for j in range(nf) for i in range(nf)):
        rfails.append("X not symmetric")
    pidx = {}
    for j, (a, b) in enumerate(NE):
        pidx[(min(a, b), max(a, b))] = j
    nbr = [set(i for i in range(nf) if Xl[j][i]) for j in range(nf)]

    def fvB(y, z):
        return pidx[(min(y, z), max(y, z))]

    bases = []
    for e in range(m):
        for f in range(m):
            if e == f:
                continue
            p, pp, q, qq = 2 * e, 2 * e + 1, 2 * f, 2 * f + 1
            a, b, c, d = fvB(p, q), fvB(p, qq), fvB(pp, q), fvB(pp, qq)
            if (b in nbr[a] and c in nbr[a] and b in nbr[d] and c in nbr[d]
                    and d not in nbr[a] and c not in nbr[b]):
                bases.append((e, f))

    def bip(Xc, Yc):
        nb, twice = {}, 0
        for v in Xc:
            nb[v] = sorted(w for w in Yc if w in nbr[v])
            twice += sum(1 for w in Xc if w in nbr[v])
        for v in Yc:
            nb[v] = sorted(w for w in Xc if w in nbr[v])
            twice += sum(1 for w in Yc if w in nbr[v])
        ok = all(len(nb[v]) == 2 for v in nb)
        comps = []
        if ok:
            done = set()
            for s in list(Xc) + list(Yc):
                if s in done:
                    continue
                cyc, prev, cur = [s], None, s
                while True:
                    nxt = [w for w in nb[cur] if w != prev][0]
                    if nxt == s:
                        break
                    cyc.append(nxt)
                    prev, cur = cur, nxt
                done.update(cyc)
                comps.append(frozenset(cyc))
        return ok, nb, comps, twice // 2

    def base_B(e, f, PT):
        fails = []

        def chk(cond, msg):
            if not cond:
                fails.append(msg)
            return bool(cond)

        p, pp, q, qq = 2 * e, 2 * e + 1, 2 * f, 2 * f + 1
        PTs = set(PT)
        cv = {"pq": fvB(p, q), "pqq": fvB(p, qq), "ppq": fvB(pp, q), "ppqq": fvB(pp, qq)}
        zs = {"Fp": p, "Fpp": pp, "Fq": q, "Fqq": qq}
        cls = {}
        for nm, z in zs.items():
            cls[nm] = sorted(j for j, (a, b) in enumerate(NE)
                             if (a == z and b in PTs) or (b == z and a in PTs))
        W = sorted(j for j, (a, b) in enumerate(NE) if a in PTs and b in PTs)
        Vc = {c: sorted(w for w in W if cv[c] in nbr[w]) for c in cv}
        allv = [v for c in Vc for v in Vc[c]]
        chk(len(allv) == len(set(allv)), "cells not pairwise disjoint")
        for nm in cls:
            chk(len(cls[nm]) == len(PT), f"class {nm} size")
        for c in Vc:
            chk(len(Vc[c]) == len(PT), f"cell {c} size")
        cls.update({"Vpq": Vc["pq"], "Vpqq": Vc["pqq"], "Vppq": Vc["ppq"], "Vppqq": Vc["ppqq"]})

        pairs, nbs = {}, {}
        for name, X, Y in PAIRS:
            ok, nb, comps, within = bip(cls[X], cls[Y])
            chk(ok, f"{name}: not 2-regular")
            inv = None
            if name in ANTI:
                chk(set(flip[v] for v in cls[X]) == set(cls[Y]), f"{name}: t does not map {X} onto {Y}")
                chk(all(flip[w] in nbr[flip[v]] for v in nb for w in nb[v]), f"{name}: t not an edge map")
                if ok:
                    invc = [c for c in comps if frozenset(flip[v] for v in c) == c]
                    inv = [len(invc), sorted(len(c) for c in invc)]
            pairs[name] = [ok, sorted(len(c) for c in comps) if ok else None, within, inv]
            nbs[name] = nb

        def labels(L):
            p0, p1 = 2 * L, 2 * L + 1
            Y = [y for y in range(k) if y // 2 != L]
            mu, nu = {}, {}
            for x in PT:
                ux = fvB(p0, x)
                ys = [y for y in Y if fvB(p0, y) in nbr[ux]]
                chk(len(ys) == 1, f"mu at line {L}, point {x}: {len(ys)} neighbours")
                mu[x] = ys[0] if len(ys) == 1 else None
                zz = [y for y in Y if fvB(p1, y ^ 1) in nbr[ux]]
                chk(len(zz) == 1, f"nu at line {L}, point {x}: {len(zz)} neighbours")
                nu[x] = zz[0] if len(zz) == 1 else None
            lab = {}
            for s in range(m):
                if s in (e, f):
                    continue
                pts = (2 * s, 2 * s + 1)
                cA = all(mu[x] == (x ^ 1) for x in pts)
                cB = all(nu[x] == (x ^ 1) for x in pts)
                lab[s] = "K" if (cA and cB) else "A" if cA else "B" if cB else "Z"
            return lab

        labE, labF = labels(e), labels(f)

        Qres = {}
        for cname, Yn, pname in QSPEC:
            X = cls[cname]
            nb = nbs[pname]
            io = {}
            for w in X:
                xs = [x for x in PT if fvB(p, x) in nbr[w]]
                if chk(len(xs) == 1, f"iota {cname}: vertex {w}: {len(xs)} points"):
                    io[w] = xs[0]
            chk(len(io) == len(X) and sorted(io.values()) == sorted(PT),
                f"iota {cname} not bijective onto P_T")
            Xset = set(X)
            complete, edges = True, []
            for w in X:
                for w2 in nb[w]:
                    fl = flip[w2]
                    chk(fl in Xset, f"flip of {Yn} vertex {w2} not in {cname}")
                    if w in io and fl in io:
                        edges.append((io[w], io[fl]))
                    else:
                        complete = False
            inc = {x: [] for x in PT}
            for eid, (x, y) in enumerate(edges):
                inc[x].append((eid, y))
                inc[y].append((eid, x))
            regular = complete and len(edges) == 2 * len(X) and all(len(inc[x]) == 2 for x in PT)
            chk(regular, f"Q {cname} not 2-regular")
            if not complete:
                Qres[cname] = None
                continue
            degs = [[d, c] for d, c in sorted(Counter(len(inc[x]) for x in PT).items())]
            par = {x: x for x in PT}

            def find(x):
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x

            for x, y in edges:
                par[find(x)] = find(y)
            sizes = sorted(Counter(find(x) for x in PT).values())
            twins = [x for x, y in edges if y == x ^ 1]
            Qres[cname] = [sizes, sum(1 for z in sizes if z % 2), len(twins),
                           sorted(labE[x // 2] for x in twins), degs]

        return {
            "PT": len(PT), "W": len(W), "pairs": pairs, "Q": Qres,
            "lab_e": [[s, labE[s]] for s in sorted(labE)],
            "n_e": sum(1 for s in labE if labE[s] != "K"),
            "cnt_e": [[l, c] for l, c in sorted(Counter(labE.values()).items())],
            "lab_f": [[s, labF[s]] for s in sorted(labF)],
            "n_f": sum(1 for s in labF if labF[s] != "K"),
            "cnt_f": [[l, c] for l, c in sorted(Counter(labF.values()).items())],
            "fails": fails,
        }

    first = Counter(e for e, _ in bases)
    per, skipped = {}, 0
    for e, f in bases:
        PT = [x for x in range(k) if x // 2 not in (e, f)]
        if not PT:
            skipped += 1
            continue
        try:
            res = base_B(e, f, PT)
        except Exception as ex:
            res = {"error": repr(ex)}
        res["kappa_e"] = first[e]
        res["kappa_f"] = first[f]
        per[f"{e},{f}"] = res
    return {"bases": [f"{e},{f}" for e, f in bases], "skipped": skipped, "per": per,
            "fails": rfails}


def main(argv):
    gname = argv[1]
    data = pickle.load(open(PKL, "rb"))
    names = Counter(c["graph"] for c in data)
    if len(argv) == 2:
        print(f"records for {gname}: {names.get(gname, 0)}; all graph names: {sorted(names.items())}")
        return 0
    if gname not in names:
        print(f"unknown graph {gname!r}; names: {sorted(names)}")
        return 2
    start, end = int(argv[2]), int(argv[3])
    recs = [c for c in data if c["graph"] == gname]
    if not (0 <= start <= end <= len(recs)):
        print(f"range {start}..{end} outside 0..{len(recs)}")
        return 2
    os.makedirs(PIECES, exist_ok=True)
    tag = gname.replace("'", "p")
    stem = os.path.join(PIECES, f"{tag}_{start}_{end}")
    t0 = time.time()
    lines, recsum = [], []
    for i in range(start, end):
        rec = recs[i]
        try:
            A = run_A(rec)
        except Exception as ex:
            A = {"error": repr(ex), "bases": [], "skipped": 0, "per": {}, "fails": []}
        try:
            B = run_B(rec)
        except Exception as ex:
            B = {"error": repr(ex), "bases": [], "skipped": 0, "per": {}, "fails": []}
        keys = sorted(set(A["per"]) | set(B["per"]), key=lambda s: tuple(int(v) for v in s.split(",")))
        ndis = 0
        for key in keys:
            rA, rB = A["per"].get(key), B["per"].get(key)
            line = {"graph": gname, "idx": i, "ef": key}
            if rA is not None and rB is not None:
                diff = sorted(kk for kk in set(rA) | set(rB) if rA.get(kk) != rB.get(kk))
                line["A"] = rA
                if diff:
                    ndis += 1
                    line["AB_diff"] = diff
                    line["B"] = rB
            else:
                ndis += 1
                line["only"] = "A" if rA is not None else "B"
                line["A"] = rA
                line["B"] = rB
            lines.append(line)
        recsum.append({
            "idx": i,
            "bases_A": len(A["bases"]), "bases_B": len(B["bases"]),
            "skipped_A": A["skipped"], "skipped_B": B["skipped"],
            "bases_equal": A["bases"] == B["bases"],
            "err_A": A.get("error"), "err_B": B.get("error"),
            "fails_A": A["fails"], "fails_B": B["fails"],
            "base_fails_A": sum(len(r.get("fails", [])) for r in A["per"].values()),
            "base_fails_B": sum(len(r.get("fails", [])) for r in B["per"].values()),
            "base_errors_A": sum(1 for r in A["per"].values() if "error" in r),
            "base_errors_B": sum(1 for r in B["per"].values() if "error" in r),
            "n_disagree": ndis,
        })
    with open(stem + ".jsonl", "w") as fh:
        for line in lines:
            fh.write(json.dumps(line, sort_keys=True) + "\n")
    summary = {"graph": gname, "start": start, "end": end, "records": recsum,
               "wall_s": round(time.time() - t0, 1)}
    with open(stem + ".summary.json", "w") as fh:
        json.dump(summary, fh, indent=1, sort_keys=True)
    nA = sum(r["bases_A"] for r in recsum)
    nB = sum(r["bases_B"] for r in recsum)
    print(f"piece {gname} [{start},{end}): records {end - start}, bases A {nA} B {nB}, "
          f"skipped A {sum(r['skipped_A'] for r in recsum)}, lines {len(lines)}, "
          f"disagreements {sum(r['n_disagree'] for r in recsum)}, "
          f"base fails A {sum(r['base_fails_A'] for r in recsum)} B {sum(r['base_fails_B'] for r in recsum)}, "
          f"wall {time.time() - t0:.1f}s")
    print(f"written {stem}.jsonl and .summary.json")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
