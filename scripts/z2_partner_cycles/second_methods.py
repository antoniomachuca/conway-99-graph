"""Prompt 45: second, independent methods for O4/C2, O3/C3 and the Stab(a) group (EXPLORED).

1. Stab(a) by a second enumeration: lines assigned in reverse order, every partial map checked
   on the rebuilt adjacency A (numpy), not on the X list. The element
   set is compared with method 1 (stab_points, re-implemented here verbatim is NOT used: method 1
   is read back from its own script's output counts only). Full closure: all |G|^2 products.
2. C2: odd rotations read at the base level, from the base sequences of H2's
   cycle_table.jsonl and the line permutation of each element.
3. C3: apex orbits from the cached Q; swap test with this group. Sign claim chi(gamma) = -1
   by (a) the vertex lift in A and (b) products of the cached S and the signed point incidence.
Output: second_methods.json and a summary on stdout.
"""
import json
import pickle
import sys
from collections import Counter, defaultdict

import numpy as np
import os
import runpy

M1 = runpy.run_path(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'stab_obstruction.py'),
                    run_name='m1')

PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"
CT = "/Users/antoniomachuca/conway_scratch/partner_cycles_p45/cycle_table.jsonl"
OUT = "/Users/antoniomachuca/conway_scratch/partner_cycles_p45/second_methods.json"


def rebuild(e):
    m = int(e["m"]); k = 2 * m
    NE = [tuple(int(v) for v in pq) for pq in e["NE"]]
    nf = len(NE); n = 1 + k + nf
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(k):
        A[0, 1 + i] = A[1 + i, 0] = 1
    for l in range(m):
        A[1 + 2 * l, 2 + 2 * l] = A[2 + 2 * l, 1 + 2 * l] = 1
    for j, (p, q) in enumerate(NE):
        for x in (p, q):
            A[1 + x, 1 + k + j] = A[1 + k + j, 1 + x] = 1
    A[1 + k:, 1 + k:] = np.asarray(e["X"], dtype=np.int64)
    assert (A @ A + A - (k - 2) * np.eye(n, dtype=np.int64) == 2).all()
    flip = [int(v) for v in e["flip"]]
    T = np.array([0] + [1 + (i ^ 1) for i in range(k)] + [1 + k + flip[j] for j in range(nf)])
    assert (A[np.ix_(T, T)] == A).all() and [v for v in range(n) if T[v] == v] == [0]
    return m, k, NE, nf, n, A, T, flip


def stab_reverse(m, k, NE, A):
    """Method 2: line images assigned for lines m-1, m-2, ..., 0; check on A."""
    fidx = {frozenset(pq): j for j, pq in enumerate(NE)}
    order = list(range(m - 1, -1, -1))
    pos = {l: i for i, l in enumerate(order)}
    comp_at = defaultdict(list)   # far vertices completed when line order[i] is placed
    for j, (p, q) in enumerate(NE):
        comp_at[max(pos[p // 2], pos[q // 2])].append(j)
    g = {}
    used = set()
    done = []
    sols = []

    def rec(i):
        if i == m:
            sols.append(tuple(g[x] for x in range(2 * m)))
            return
        l = order[i]
        for tl in range(m):
            if tl in used:
                continue
            for sgn in (0, 1):
                g[2 * l], g[2 * l + 1] = 2 * tl + sgn, 2 * tl + 1 - sgn
                new = [(1 + k + j, 1 + k + fidx[frozenset((g[NE[j][0]], g[NE[j][1]]))]) for j in comp_at[i]]
                cur = done + new
                src = np.array([s for s, _ in cur]); dst = np.array([d for _, d in cur])
                ns = np.array([s for s, _ in new]); nd = np.array([d for _, d in new])
                if len(new) == 0 or (A[np.ix_(ns, src)] == A[np.ix_(nd, dst)]).all():
                    used.add(tl)
                    done.extend(new)
                    rec(i + 1)
                    del done[len(done) - len(new):]
                    used.discard(tl)
                del g[2 * l], g[2 * l + 1]
    rec(0)
    perms = []
    for gp in sols:
        P = np.array([0] + [1 + gp[i] for i in range(k)] +
                     [1 + k + fidx[frozenset((gp[p], gp[q]))] for (p, q) in NE])
        assert (A[np.ix_(P, P)] == A).all()
        perms.append((gp, P))
    S = {tuple(P.tolist()) for _, P in perms}
    for _, P1 in perms:
        for _, P2 in perms:
            assert tuple(P1[P2].tolist()) in S, "closure"
    return perms


def main():
    data = pickle.load(open(PKL, "rb"))
    ct = defaultdict(list)
    for line in open(CT):
        r = json.loads(line)
        ct[r["inv"]].append([frozenset(b["base"]) for b in r["bases"]])
    res = Counter()
    orders = Counter()
    sign_fail = Counter()
    for idx, e in enumerate(data):
        m, k, NE, nf, n, A, T, flip = rebuild(e)
        Q = np.asarray(e["Q"], dtype=np.int64)
        S = np.asarray(e["S"], dtype=np.int64)
        rep = [int(r) for r in e["rep"]]
        no = len(rep)
        orb = {}
        for o, r in enumerate(rep):
            orb[r] = orb[flip[r]] = o
        base = [frozenset((NE[r][0] // 2, NE[r][1] // 2)) for r in rep]
        partner = [int(np.nonzero(Q[o] == 2)[0][0]) for o in range(no)]
        byb = defaultdict(list)
        for o in range(no):
            byb[base[o]].append(o)
        mate = [None] * no
        for o1, o2 in byb.values():
            mate[o1], mate[o2] = o2, o1

        def gsign(o, l):
            p, q = NE[rep[o]]
            x = p if p // 2 == l else q
            assert x // 2 == l
            return 1 if x % 2 == 0 else -1

        # ---- sign claim chi(gamma) = -1, two methods, on every non-loop orbit
        for o in range(no):
            if partner[o] == mate[o]:
                continue
            po = partner[o]
            kind = len(base[o] & base[po])
            ws = [w for w in range(no) if Q[o, w] == 1 and Q[w, po] == 1]
            assert len(ws) == 2 - kind
            # method (b): cached S and point incidence
            if kind == 0:
                prod_b = S[o, ws[0]] * S[ws[0], po] * S[po, ws[1]] * S[ws[1], o]
            else:
                (l,) = tuple(base[o] & base[po])
                prod_b = gsign(o, l) * gsign(po, l) * S[po, ws[0]] * S[ws[0], o]
            # method (a): vertex lift u -> c -> z -> td -> tu in A
            u = 1 + k + rep[o]
            zz = [int(x) for x in np.nonzero(A[u])[0] if x > k and orb[int(x) - 1 - k] == po]
            assert len(zz) == 2
            z, tz = zz
            c = int(np.nonzero(A[u] & A[z])[0][0])
            d = int(np.nonzero(A[u] & A[tz])[0][0])
            td = int(T[d])
            lift_ok = A[c, z] == 1 and A[z, td] == 1 and A[td, int(T[u])] == 1 and A[u, c] == 1
            res[("partner sign", kind, int(prod_b), bool(lift_ok))] += 1
            # mate step over {e, s}
            e1, e2 = sorted(base[o])
            mo = mate[o]
            prod_mb = gsign(o, e1) * gsign(mo, e1) * gsign(mo, e2) * gsign(o, e2)
            y = 1 + k + rep[o]
            pt_e = [x for x in range(1, k + 1) if A[y, x] and (x - 1) // 2 == e1][0]
            m1 = [x for x in np.nonzero(A[pt_e])[0] if x > k and orb[int(x) - 1 - k] == mo]
            assert len(m1) == 1
            m1 = int(m1[0])
            pt_s = [x for x in range(1, k + 1) if A[m1, x] and (x - 1) // 2 == e2][0]
            end = [x for x in np.nonzero(A[pt_s])[0] if x > k and orb[int(x) - 1 - k] == o]
            assert len(end) == 1
            res[("mate sign", int(prod_mb), bool(int(end[0]) == int(T[y])))] += 1
        if e["graph"] not in ("Gamma3", "Gamma4"):
            continue
        perms = stab_reverse(m, k, NE, A)
        sols1, _ = M1["stab_points"](m, NE, np.asarray(e["X"], dtype=np.int64))
        same = set(sols1) == {gp for gp, _ in perms}
        orders[(e["graph"], len(perms), "method1 set equal" if same else "METHOD SETS DIFFER")] += 1
        lperm = [[gp[2 * l] // 2 for l in range(m)] for gp, _ in perms]
        # ---- C2 base-level odd rotations
        for B in ct[idx]:
            L = len(B)
            pos = {b: i for i, b in enumerate(B)}
            odd = refl = False
            for lp in lperm:
                gB = [frozenset(lp[x] for x in b) for b in B]
                if not all(b in pos for b in gB):
                    continue
                r = (pos[gB[0]]) % L
                if all(pos[gB[i]] == (i + r) % L for i in range(L)):
                    if r % 2 == 1:
                        odd = True
                elif all(pos[gB[i]] == (r - i) % L for i in range(L)):
                    refl = True
                else:
                    raise AssertionError("not dihedral on bases")
            res[("C2 base-level", e["graph"], L, "odd rotation" if odd else "-",
                 "reflection" if refl else "-")] += 1
        # ---- C3 swap tests with apexes from Q
        gorb = [[orb[int(P[1 + k + rep[o]]) - 1 - k] for o in range(no)] for _, P in perms]
        seen = set()
        for o0 in range(no):
            if o0 in seen or partner[o0] == mate[o0]:
                continue
            seq, o = [], o0
            while True:
                seq += [o, mate[o]]
                o = partner[mate[o]]
                if o == o0:
                    break
            seen.update(seq)
            L = len(seq) // 2
            for i in range(L):
                oi, oo = seq[2 * i], seq[2 * i + 1]
                e1, e2 = sorted(base[oi])
                sw = any(go[oi] == oi and lp[e1] == e2 and lp[e2] == e1 for go, lp in zip(gorb, lperm))
                res[("C3 mate", e["graph"], L, "swap" if sw else "no swap")] += 1
                po = partner[oo]
                kind = len(base[oo] & base[po])
                ws = [w for w in range(no) if Q[oo, w] == 1 and Q[w, po] == 1]
                if kind == 1:
                    res[("C3 partner", e["graph"], L, "kind 1", "point vs far")] += 1
                    continue
                w1, w2 = ws
                sw = any(go[oo] == oo and go[po] == po and go[w1] == w2 and go[w2] == w1 for go in gorb)
                res[("C3 partner", e["graph"], L, "kind 0", "swap" if sw else "no swap")] += 1
    out = {"group_orders_method2": [[list(kk), v] for kk, v in sorted(orders.items())],
           "counts": [[list(map(str, kk)), v] for kk, v in sorted(res.items(), key=str)]}
    json.dump(out, open(OUT, "w"), indent=1)
    print("Stab(a) method 2 (reverse order, checked on A, full closure):", dict(orders))
    for kk, v in sorted(res.items(), key=str):
        print(kk, v)
    return 0


if __name__ == "__main__":
    sys.exit(main())
