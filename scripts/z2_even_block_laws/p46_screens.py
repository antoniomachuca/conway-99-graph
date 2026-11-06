"""Prompt 46: control screens for the candidates C1, C2, C3 (EXPLORED tool, 2026-11-06).

  python3 -I -B p46_screens.py [OUTDIR]

Input: ~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl (363 control involutions).
Two methods throughout:
  A: the full adjacency rebuilt from NE and X (asserted srg(n, k, 1, 2), t an automorphism
     fixing only a); partner, mate, Fix, Phi, slots and line witnesses read off A.
  B: the cached star maps mu, nu (= nu~), phi and Q of the pickle.
Definitions: candidates.md and prompt 46 section 2. Writes p46_c1.json, p46_c2.json,
p46_c3.json and prints a summary.
"""
import os
import pickle
import sys
import json
from collections import Counter, defaultdict
from itertools import combinations

import numpy as np

PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"
OUT = sys.argv[1] if len(sys.argv) > 1 else "/Users/antoniomachuca/conway_scratch/even_block_p46"


def build(c):
    m = int(c["m"])
    k = 2 * m
    NE = [tuple(int(v) for v in pq) for pq in c["NE"]]
    nf = len(NE)
    assert nf == 2 * m * (m - 1)
    n = 1 + k + nf
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(k):
        A[0, 1 + i] = A[1 + i, 0] = 1
    for l in range(m):
        A[1 + 2 * l, 2 + 2 * l] = A[2 + 2 * l, 1 + 2 * l] = 1
    for j, (p, q) in enumerate(NE):
        assert p // 2 != q // 2
        for x in (p, q):
            A[1 + x, 1 + k + j] = A[1 + k + j, 1 + x] = 1
    X = np.asarray(c["X"], dtype=np.int64)
    A[1 + k:, 1 + k:] = X
    assert (A == A.T).all() and not np.diag(A).any()
    assert (A @ A + A - (k - 2) * np.eye(n, dtype=np.int64) == 2).all(), "not srg(n,k,1,2)"
    flip = [int(v) for v in c["flip"]]
    T = np.array([0] + [1 + (i ^ 1) for i in range(k)] + [1 + k + flip[j] for j in range(nf)])
    assert (A[np.ix_(T, T)] == A).all(), "t not an automorphism"
    assert [v for v in range(n) if T[v] == v] == [0]
    idx = {tuple(sorted(pq)): j for j, pq in enumerate(NE)}
    F = A[1 + k:, 1 + k:]
    return m, k, NE, nf, A, F, flip, idx


def partner_A(m, NE, nf, A, F, flip):
    k = 2 * m
    orb, reps = {}, []
    for j in range(nf):
        if j not in orb:
            orb[j] = orb[flip[j]] = len(reps)
            reps.append(j)
    no = len(reps)
    base = [frozenset((NE[r][0] // 2, NE[r][1] // 2)) for r in reps]
    part = []
    for o, y in enumerate(reps):
        com = [int(j) for j in np.nonzero(F[y] & F[flip[y]])[0]]
        assert len(com) == 2 and flip[com[0]] == com[1]
        part.append(orb[com[0]])
    assert all(part[part[o]] == o != part[o] for o in range(no))
    byb = defaultdict(list)
    for o in range(no):
        byb[base[o]].append(o)
    mate = [None] * no
    for o1, o2 in byb.values():
        mate[o1], mate[o2] = o2, o1
    return orb, reps, base, part, mate


def partner_B(c, nf, flip):
    rep = [int(v) for v in c["rep"]]
    orbB = [None] * nf
    for o, r in enumerate(rep):
        for j in (r, flip[r]):
            assert orbB[j] is None
            orbB[j] = o
    Q = c["Q"]
    part = []
    for o in range(len(rep)):
        cand = [o2 for o2 in range(len(rep)) if Q[o][o2] == 2]
        assert len(cand) == 1
        part.append(cand[0])
    return orbB, part


def cycles_of(part, mate, base):
    seen, cyc = set(), []
    for o0 in range(len(part)):
        if o0 in seen:
            continue
        seq, o = [], o0
        while True:
            seen.add(o)
            seen.add(mate[o])
            seq.append((o, mate[o]))
            o = part[mate[o]]
            if o == o0:
                break
        cyc.append(seq)
    return cyc


def main():
    data = pickle.load(open(PKL, "rb"))
    assert len(data) == 363
    S = {"c1": Counter(), "c2": Counter(), "c3": Counter()}
    c2_off = Counter()
    c3_lines = []
    for inv, c in enumerate(data):
        g = c["graph"]
        m, k, NE, nf, A, F, flip, idx = build(c)
        mu, nu, phi = c["mu"], c["nu"], c["phi"]

        def fv(u, v):
            return idx[tuple(sorted((u, v)))]

        # star maps: asserts and the A-reading of mu, nu~
        for p in range(k):
            Y = [x for x in range(k) if x // 2 != p // 2]
            for h in (mu[p], nu[p]):
                assert sorted(h) == Y and all(h[h[x]] == x and h[x] != x for x in Y)
            for x in Y:
                assert F[fv(p, x), fv(p, mu[p][x])] == 1
                assert F[fv(p, x), fv(p ^ 1, nu[p][x] ^ 1)] == 1
        for e in range(m):
            p = 2 * e
            for s in range(m):
                if s != e:
                    assert not (nu[p][2 * s] == mu[p][2 * s ^ 1] and nu[p][2 * s ^ 1] == mu[p][2 * s]), \
                        "twisted line"
        orb, reps, base, part, mate = partner_A(m, NE, nf, A, F, flip)
        members = defaultdict(list)
        for j in range(nf):
            members[orb[j]].append(j)
        orbB, partB = partner_B(c, nf, flip)
        toA = {orbB[r]: orb[r] for r in range(nf)}
        assert all(part[toA[o]] == toA[partB[o]] for o in range(len(partB)))
        K = {base[o] for o in range(len(base)) if part[o] == mate[o]}
        assert K == {frozenset(int(v) for v in kk) for kk in c["K"]}

        def step(o, e, s):
            b2 = base[part[o]]
            return "e" if e in b2 else "s" if s in b2 else "0"

        def stepB(j, e, s):
            o = orbB[j]
            r = c["rep"][partB[o]]
            b2 = {NE[r][0] // 2, NE[r][1] // 2}
            return "e" if e in b2 else "s" if s in b2 else "0"

        def phiA(pt, j):
            return {x for x in range(k) if x // 2 != pt // 2 and F[j, fv(pt, x)]}

        # ---------------- C1 ----------------
        for e in range(m):
            p = 2 * e
            Y = [x for x in range(k) if x // 2 != e]
            FixB = {x for x in Y if mu[p][x] == nu[p][x]}
            # L1 via A: components of F_e
            Fe = [fv(q, x) for q in (p, p + 1) for x in Y]
            Fs = set(Fe)
            nb = {u: [w for w in Fe if F[u, w]] for u in Fe}
            assert all(len(v) == 2 for v in nb.values()), "F_e not 2-regular"
            comp = {}
            for u in Fe:
                if u in comp:
                    continue
                st, cs = [u], {u}
                while st:
                    z = st.pop()
                    for w in nb[z]:
                        if w not in cs:
                            cs.add(w)
                            st.append(w)
                for z in cs:
                    comp[z] = frozenset(cs)
            FixA = {x for x in Y if len(comp[fv(p, x)]) == 4 and flip[fv(p, x)] in comp[fv(p, x)]}
            S["c1"][f"L1 Fix(A: t-inv 4-cycles) == Fix(B: mu=nu): {FixA == FixB}"] += 1
            for x in FixA:
                o = orb[fv(p, x)]
                sq = {fv(p, x), flip[fv(p, x)]} | set(members[part[o]])
                S["c1"][f"L1 4-cycle == partner square: {sq == set(comp[fv(p, x)])}"] += 1
            for s in range(m):
                if s == e:
                    continue
                x = 2 * s
                v = [fv(p, x), fv(p + 1, x + 1), fv(p, x + 1), fv(p + 1, x)]
                kindB = c["Q"][orbB[v[0]]][orbB[v[2]]]
                dv = F[:, v].sum(axis=1)
                cnt = Counter(int(d) for d in dv)
                slots = sum(cc * d * (d - 1) // 2 for d, cc in cnt.items())
                want = {0: 8, 1: 6, 2: 4}[kindB]
                S["c1"][f"L2 slots kind {kindB}: {slots == want}"] += 1
                if kindB == 0:
                    S["c1"][f"L2 max d at Z base: {max(cnt)}"] += 1
                    for oo, (va, vb) in ((orb[v[0]], (v[0], v[1])), (orb[v[2]], (v[2], v[3]))):
                        pv = members[part[oo]]
                        ds = sorted(int(dv[u]) for u in pv)
                        kd = len(base[oo] & base[part[oo]])
                        S["c1"][f"L2 partner d by kind{kd}: {tuple(ds)}"] += 1
                    for u in np.nonzero(dv == 3)[0]:
                        if True:
                            S["c1"]["L2 d=3 vertex is a partner vertex: " + str(
                                orb[u] in (part[orb[v[0]]], part[orb[v[2]]]))] += 1
                    pa = (step(orb[v[0]], e, s), step(orb[v[2]], e, s))
                    pb = (stepB(v[0], e, s), stepB(v[2], e, s))
                    assert pa == pb
                    S["c1"][f"step pair {g} {''.join(sorted(pa))}"] += 1
                # L3: s Z or B at e (mu_p x != x')
                if mu[p][x] != x + 1:
                    com = [int(j) for j in np.nonzero(F[fv(p, x)] & F[fv(p, x + 1)])[0]]
                    assert len(com) == 1, "second common neighbour"
                    cw = com[0]
                    pts = {NE[cw][0] // 2, NE[cw][1] // 2}
                    S["c1"][f"L3 witness avoids E_e: {e not in pts}"] += 1
                    S["c1"][f"L3 Phi_p(witness) == E_s (A): {phiA(p, cw) == {x, x + 1}}"] += 1
                    S["c1"][f"L3 Phi_p(witness) == E_s (B): {set(phi[p][cw]) == {x, x + 1}}"] += 1
                    ht = (mu[x][p] == nu[x][p + 1]) or (nu[x][p] == mu[x][p + 1])
                    S["c1"][f"L3 witness meets E_s == half-twist of e at s: {(s in pts) == ht}"] += 1
                    S["c1"][f"L3 half-twist of e at s: {ht}"] += 1
                    if {x, x + 1} & FixB:
                        htes = (mu[p][x] == nu[p][x + 1]) or (nu[p][x] == mu[p][x + 1])
                        S["c1"][f"L3 Fix-carrying s has no half-twist at e: {not htes}"] += 1

        # ---------------- cycles ----------------
        cyc = cycles_of(part, mate, base)
        nonloop = [cy for cy in cyc if part[cy[0][0]] != cy[0][1]]

        # ---------------- C2 ----------------
        for cy in nonloop:
            bs = [base[o] for o, _ in cy]
            common = frozenset.intersection(*bs)
            if len(common) != 1:
                continue
            (e,) = tuple(common)
            p = 2 * e
            ell = len(bs)
            lines = [next(iter(b - {e})) for b in bs]
            Y = [x for x in range(k) if x // 2 != e]
            assert all(mu[p][x] == nu[p][x] for x in Y if x // 2 in lines), "mu != nu on a star cycle"
            S["c2"][f"star cycle {g} length {ell}"] += 1
            for i, si in enumerate(lines):
                prv, nxt = lines[(i - 1) % ell], lines[(i + 1) % ell]
                ai = [a for a in (2 * si, 2 * si + 1) if mu[p][a] // 2 == prv]
                assert len(ai) == 1 or ell == 2
                a = ai[0]
                # (i) p, p' not in Fix_{a}: B from mu/nu at a; A from partner bases
                notfixB = mu[a][p] != nu[a][p] and mu[a][p + 1] != nu[a][p + 1]
                o_p, o_pp = orb[fv(a, p)], orb[fv(a, p + 1)]
                notfixA = si not in base[part[o_p]] and si not in base[part[o_pp]]
                S["c2"][f"(i) p,p' not in Fix_s: A {notfixA} B {notfixB}"] += 1
                # (ii) partner of O^a_p over {e, prv}, of O^a_p' over {e, nxt}
                okA = base[part[o_p]] == frozenset((e, prv)) and base[part[o_pp]] == frozenset((e, nxt))
                okB = True
                for pt, ln in ((p, prv), (p + 1, nxt)):
                    o = orbB[fv(a, pt)]
                    r = c["rep"][partB[o]]
                    okB &= {NE[r][0] // 2, NE[r][1] // 2} == {e, ln}
                    w = r
                    iA = phiA(a, w) & phiA(a, flip[w])
                    iB = set(phi[a][w]) & set(phi[a][flip[w]])
                    S["c2"][f"(ii) Phi_a(w) & Phi_a(tw) == {{pt}}: A {iA == {pt}} B {iB == {pt}}"] += 1
                S["c2"][f"(ii) partner bases: A {okA} B {okB}"] += 1
                # C2': offsets of the lines of mu_a(p), mu_a(p'), nu_a(p), nu_a(p')
                for name, y in (("mu p", mu[a][p]), ("mu p'", mu[a][p + 1]),
                                ("nu p", nu[a][p]), ("nu p'", nu[a][p + 1])):
                    ln = y // 2
                    if ln in lines:
                        off = (lines.index(ln) - i) % ell
                        tag = f"C-offset {off}"
                    elif frozenset((e, ln)) in K:
                        tag = "K line of e"
                    else:
                        tag = "other"
                    c2_off[(g, ell, name, tag)] += 1
                antip = lines[(i + ell // 2) % ell] if ell % 2 == 0 else None
                S["c2"][f"C2' mu_a(p) on antipode: {antip is not None and mu[a][p] // 2 == antip}"] += 1

        # ---------------- C3 ----------------
        kind0 = [cy for cy in nonloop if all(len(base[o] & base[part[mate[o]]]) == 0 for o, _ in cy)]
        for cy in kind0:
            deg = Counter(l for o, _ in cy for l in base[o])
            S["c3"][f"K0E kind-0 cycle {g} len {len(cy)}: all degrees even {all(d % 2 == 0 for d in deg.values())}"] += 1
            S["c3"][f"K0E degree multiset {g}: {tuple(sorted(deg.values()))}"] += 1
        cyc_of_base = {}
        for ci, cy in enumerate(nonloop):
            for o, _ in cy:
                cyc_of_base[base[o]] = ci
        for e in range(m):
            p = 2 * e
            Y = [x for x in range(k) if x // 2 != e]
            Ke = {s for s in range(m) if s != e and frozenset((e, s)) in K}
            nonK = [s for s in range(m) if s != e and s not in Ke]
            # method A: steps from the rebuilt partner; method B: steps from Q
            stA = Counter()
            stB = Counter()
            pairs = {}
            for s in nonK:
                pa = tuple(sorted(step(orb[fv(p, x)], e, s) for x in (2 * s, 2 * s + 1)))
                pb = tuple(sorted(stepB(fv(p, x), e, s) for x in (2 * s, 2 * s + 1)))
                stA.update(pa)
                stB.update(pb)
                pairs[s] = pa
            assert stA == stB
            fe = stA["e"] // 2
            S["c3"][f"S_e mod 4 = {stA['s'] % 4}, Z_e mod 4 = {stA['0'] % 4} (A==B)"] += 1
            if fe == 0 and nonK:
                ss = [s for s in nonK if pairs[s] == ("s", "s")]
                zz = [s for s in nonK if pairs[s] == ("0", "0")]
                S["c3"][f"f=0 line {g} nonK {len(nonK)}: sigma {len(ss)} zeta {len(zz)} turns {len(nonK) - len(ss) - len(zz)}"] += 1
                ap = {}
                for s in ss:
                    cy = nonloop[cyc_of_base[frozenset((e, s))]]
                    bs = [base[o] for o, _ in cy]
                    assert all(s in b for b in bs), "(s,s) base not on a star cycle at s"
                    lines = [next(iter(b - {s})) for b in bs]
                    ell = len(lines)
                    if ell % 2:
                        ap[s] = None
                        continue
                    ap[s] = lines[(lines.index(e) + ell // 2) % ell]
                inv_ok = all(ap[s] is not None and ap[s] in ap and ap[ap[s]] == s and ap[s] != s for s in ss)
                S["c3"][f"AP antipode map is a fpf involution on the (s,s) lines {g}: {inv_ok}"] += 1
                S["c3"][f"AP antipode lands on: " + str(Counter(
                    "(s,s) line" if ap[s] in ap else "K line of e" if ap[s] in Ke else "(0,0) line"
                    for s in ss))] += 1
                c3_lines.append({"graph": g, "inv": inv, "e": e, "sigma": ss, "zeta": zz, "ap": ap})

    with open(os.path.join(OUT, "p46_c1.json"), "w") as fh:
        json.dump(sorted(S["c1"].items()), fh, indent=0)
    with open(os.path.join(OUT, "p46_c2.json"), "w") as fh:
        json.dump({"summary": sorted(S["c2"].items()),
                   "offsets": sorted([list(k_) + [v] for k_, v in c2_off.items()])}, fh, indent=0)
    with open(os.path.join(OUT, "p46_c3.json"), "w") as fh:
        json.dump({"summary": sorted(S["c3"].items()), "f0_lines": c3_lines}, fh, indent=0)
    for key in ("c1", "c2", "c3"):
        print(f"== {key}")
        for kk, vv in sorted(S[key].items()):
            print(f"  {kk}: {vv}")
    print("== c2 offsets (graph, length, map, where)")
    for kk, vv in sorted(c2_off.items()):
        print(f"  {kk}: {vv}")


if __name__ == "__main__":
    main()
