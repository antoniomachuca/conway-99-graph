#!/usr/bin/env python3
"""Prompt 41, lead 2.4 (candidate C4): the partner pairing at a line, on the controls.

pi(O) for a far orbit O = {y, ty} is the orbit of the common neighbours of y and ty.
Per line e (p = 2e), the orbits O_x = {{p,x},{p',x'}}, x off E_e, split by the base of pi(O_x):
  K-case  same base {e, s}                       (2 kappa_e orbits),
  via e   another base through e                 (2 f_e orbits),
  far end a base through s = edge(x), not e       (g_e orbits),
  case 3  a base disjoint from {e, s}            (c3(e) orbits).
Method 1 reads pi and the four classes from the graph (far-far adjacency X) and checks
  (P1) pi is a fixed-point-free involution, Q(O,O') = |N(y) cap O'| = 2 iff O' = pi(O),
  (P3) K-case orbits are exactly the orbits over the cache K,
  (P4) non-twin Fix points of the star at p lie on Z-edges and f_e <= z_e; orbits over an
       L-base (Q = 1) are in case 3,
  (P5) sum_e c3(e) = 4 D, D = #pairs with disjoint bases; sum_e g_e = 2 sum_e f_e.
Method 2 builds pi from the cache stars only (Fix at an end, else the touching W-orbit of
the cache Phi, checked against the far-end description when both apply), and the counts by
formula: kappa_e from K, f_e = #non-twin common pairs of (mu_p, nu_p),
g_e = sum_s |Fix_nt(2s) cap E_e|, c3(e) = 2(m-1) - 2 kappa_e - 2 f_e - g_e,
D = m(m-1)/2 - |K| - sum_e f_e.
Both write the same fields; compare_methods.py compares them.

Usage: python3 -I partner_screen.py CACHE OUT.json --method {1,2}
"""
import argparse
import collections
import hashlib
import json
import pickle

import numpy as np


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cache")
    ap.add_argument("out")
    ap.add_argument("--method", type=int, choices=(1, 2), required=True)
    args = ap.parse_args()
    C = pickle.load(open(args.cache, "rb"))
    fails = collections.Counter()
    digest = collections.defaultdict(hashlib.sha256)
    tab = collections.Counter()      # (graph, |K|, D, sum f, sorted (kappa,f,g,c3) per line)
    nrec = collections.Counter()
    lbase_orbits = collections.Counter()
    for ci, c in enumerate(C):
        g, m, NE, idx = c["graph"], c["m"], c["NE"], c["idx"]
        flip = [int(f) for f in c["flip"]]
        nf = len(NE)
        nrec[g] += 1
        orb = [min(v, flip[v]) for v in range(nf)]

        def base(v):
            x, y = NE[v]
            return frozenset((x // 2, y // 2))

        def far(x, y):
            return idx[tuple(sorted((x, y)))]

        Kc = {frozenset(k) for k in c["K"]}
        mu, nu = c["mu"], c["nu"]
        pi = {}
        if args.method == 1:
            X = np.asarray(c["X"], dtype=bool)
            for v in range(nf):
                if orb[v] != v:
                    continue
                cn = np.nonzero(X[v] & X[flip[v]])[0].tolist()
                if len(cn) != 2 or flip[cn[0]] != cn[1]:
                    fails["P1_common"] += 1
                    continue
                pi[v] = orb[cn[0]]
            for O, O2 in pi.items():
                if O2 == O or pi.get(O2) != O:
                    fails["P1_involution"] += 1
                # Q(O, O') = |N(y) cap O'|
                row = collections.Counter(orb[z] for z in np.nonzero(X[O])[0].tolist())
                for O3, q in row.items():
                    if (q == 2) != (O3 == O2):
                        fails["P1_Q"] += 1
                if row.get(O, 0):
                    fails["P1_Q_self"] += 1
        else:
            def fixed(u, w):
                return mu[u][w] == nu[u][w]

            for v in range(nf):
                if orb[v] != v:
                    continue
                u, w = NE[v]
                cands = []
                for (a1, b1) in ((u, w), (w, u)):
                    if fixed(a1, b1):
                        cands.append(orb[far(a1, mu[a1][b1])])
                # touching W-orbit at w from anchor u (and at u from anchor w)
                for (a1, b1) in ((u, w), (w, u)):
                    if fixed(a1, b1):
                        continue
                    ph = c["phi"][a1]
                    tw = [z for z in ph if b1 in ph[z] and b1 in ph[flip[z]]]
                    if len(tw) != 2:
                        fails["P2_touch_count"] += 1
                        continue
                    cands.append(orb[tw[0]])
                if not cands or len(set(cands)) != 1:
                    fails["P2_ends_disagree"] += 1
                    continue
                pi[v] = cands[0]
            for O, O2 in pi.items():
                if O2 == O or pi.get(O2) != O:
                    fails["P1_involution"] += 1
        digest[g].update(repr((ci, sorted(pi.items()))).encode())
        # per-line classes
        per_line = []
        if args.method == 1:
            pairs = {frozenset((O, O2)) for O, O2 in pi.items()}
            D = sum(1 for pr in pairs if len(pr) == 2 and
                    not (base(min(pr)) & base(max(pr))))
            for e in range(m):
                p = 2 * e
                k2 = via_e = g_e = c3 = 0
                for x in range(2 * m):
                    if x // 2 == e:
                        continue
                    O = orb[far(p, x)]
                    if O not in pi:
                        fails["pi_missing"] += 1
                        continue
                    b1, b2 = base(O), base(pi[O])
                    s = x // 2
                    if b1 == b2:
                        k2 += 1
                    elif e in b2:
                        via_e += 1
                    elif s in b2:
                        g_e += 1
                    else:
                        c3 += 1
                    # L-base orbits in case 3 (Q = 1: exactly one of the two twin labels)
                    a_es = mu[p][2 * s] == 2 * s + 1
                    a_se = nu[p][2 * s] == 2 * s + 1
                    if a_es != a_se:
                        lbase_orbits[g] += 1
                        if b1 & b2:
                            fails["P4_Lbase_not_case3"] += 1
                if k2 % 2 or via_e % 2:
                    fails["parity_k2_via"] += 1
                Kset = {s for s in range(m) if frozenset((e, s)) in Kc}
                if k2 != 2 * len(Kset):
                    fails["P3_K"] += 1
                # P4: non-twin Fix points on Z-edges, f_e <= z_e
                Z = [s for s in range(m) if s != e and mu[p][2 * s] != 2 * s + 1 and nu[p][2 * s] != 2 * s + 1]
                fnt = [x for x in range(2 * m) if x // 2 != e and mu[p][x] == nu[p][x] and mu[p][x] != x ^ 1]
                if any(x // 2 not in Z for x in fnt):
                    fails["P4_Fix_on_Z"] += 1
                if via_e // 2 > len(Z):
                    fails["P4_f_le_z"] += 1
                per_line.append((k2 // 2, via_e // 2, g_e, c3))
            if sum(t[3] for t in per_line) != 4 * D:
                fails["P5_c3"] += 1
            if sum(t[2] for t in per_line) != 2 * sum(t[1] for t in per_line):
                fails["P5_g"] += 1
        else:
            fsum = 0
            fnt_pts = {}
            for e in range(m):
                p = 2 * e
                fnt_pts[e] = {x for x in range(2 * m) if x // 2 != e and mu[p][x] == nu[p][x] and mu[p][x] != x ^ 1}
            for e in range(m):
                kap = sum(1 for s in range(m) if frozenset((e, s)) in Kc)
                f_e = len(fnt_pts[e]) // 2
                g_e = sum(1 for s in range(m) if s != e for x in fnt_pts[s] if x // 2 == e)
                c3 = 2 * (m - 1) - 2 * kap - 2 * f_e - g_e
                fsum += f_e
                per_line.append((kap, f_e, g_e, c3))
            D = m * (m - 1) // 2 - len(Kc) - fsum
        tab[(g, len(Kc), D, sum(t[1] for t in per_line), tuple(sorted(per_line)))] += 1
        if ci % 60 == 0:
            print(f"[{ci}] {g} fails={dict(fails)}", flush=True)
    out = {
        "method": args.method,
        "records": dict(nrec),
        "fails": dict(fails),
        "digest": {g: h.hexdigest() for g, h in digest.items()},
        "tab": [[list(k_[:4]) + [[list(t) for t in k_[4]]], v] for k_, v in sorted(tab.items())],
    }
    json.dump(out, open(args.out, "w"), indent=0)
    print("records", dict(nrec))
    print("fails", dict(fails))
    if args.method == 1:
        print("orbit incidences on L-bases (vacuous check):", dict(lbase_orbits))
    for k_, v in sorted(tab.items()):
        print("  (graph, |K|, D, sum f)", k_[:4], "lines (kappa,f,g,c3):", collections.Counter(k_[4]), v)


if __name__ == "__main__":
    main()
