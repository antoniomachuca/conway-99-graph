#!/usr/bin/env python3
"""Prompt 41, lead 2.1: far lines through the far vertices over an edge E_e.

For every control involution of the q0 cache, every line e through a (p = 2e) and every
far line L through a far vertex over E_e, compute the components of A_N(L), the points of
L in each component, and the k-general facts used by candidate C1 (note 53):

  F1  the far lines with two vertices over E_e are the lines L_u, u off E_e with
      nu_p(u) != u'; their number is 2(m-1) - 2 * #{s : nu_p twin on E_s};
      #far lines through V_e = 4(m-1)(k/2-2) - #L_u;
  F2  in A_N(L_u), p and p' lie in one cell;
  F3  the component of p in A_N(L_u) has at least two cells (from GT2);
  LL1, Cells, LL2 (note 23 sec. 1, note 25 sec. 3.1);
  STAR the vertices of N(L) that are points or over E_e: 10 at L_u, 14 at the other lines.

--method 1: numpy adjacency, scipy components, LL2 by rows over W_L, points by mask.
--method 2: Python sets, union-find components, LL2 by columns over N(L),
            points located through the point sets of the vertices of L.
Both write a JSON summary; compare_methods.py compares the digests.

Usage: python3 -I farline_screen.py CACHE OUT.json --method {1,2}
"""
import argparse
import collections
import hashlib
import json
import pickle
import sys

import numpy as np


def full_adj(c):
    """Rebuild the graph of a cache record: a = 0, point x = 1+x, far v = 1+2m+v."""
    m, NE, X = c["m"], c["NE"], c["X"]
    n = 1 + 2 * m + len(NE)
    A = np.zeros((n, n), dtype=bool)
    for x in range(2 * m):
        A[0, 1 + x] = A[1 + x, 0] = True
    for e in range(m):
        A[1 + 2 * e, 2 + 2 * e] = A[2 + 2 * e, 1 + 2 * e] = True
    for v, (x, y) in enumerate(NE):
        for z in (x, y):
            A[1 + 2 * m + v, 1 + z] = A[1 + z, 1 + 2 * m + v] = True
    Xb = np.asarray(X, dtype=bool)
    A[1 + 2 * m:, 1 + 2 * m:] = Xb
    return A


def far_lines(A, m):
    """All triangles with three far vertices, as sorted tuples."""
    n = A.shape[0]
    f0 = 1 + 2 * m
    out = set()
    for v in range(f0, n):
        nb = np.nonzero(A[v])[0]
        for w in nb:
            if w <= v or w < f0:
                continue
            z = np.nonzero(A[v] & A[w])[0]
            if len(z) != 1:
                raise SystemExit(f"lambda fails at {v},{w}: {len(z)}")
            z = int(z[0])
            if z >= f0:
                out.add(tuple(sorted((v, int(w), z))))
    return sorted(out)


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


def analyse_line_m1(A, L, k, npts, f0):
    """Method 1. Returns (records, flags): records = sorted (size, points, LL2 lhs)."""
    n = A.shape[0]
    Lmask = np.zeros(n, dtype=bool)
    Lmask[list(L)] = True
    Ns = [np.nonzero(A[l] & ~Lmask)[0] for l in L]
    flags = collections.Counter()
    if any(len(Ni) != k - 2 for Ni in Ns):
        flags["Nsize"] += 1
    allN = np.concatenate(Ns)
    if len(set(allN.tolist())) != 3 * (k - 2):
        flags["Ndisjoint"] += 1
    grp = np.repeat(np.arange(3), k - 2)
    AN = A[np.ix_(allN, allN)]
    if not (AN.sum(1) == 3).all():
        flags["cubic"] += 1
    from scipy.sparse.csgraph import connected_components
    ncomp, lab = connected_components(AN.astype(np.int8), directed=False)
    inN = np.zeros(n, dtype=bool)
    inN[allN] = True
    Wl = np.nonzero(~inN & ~Lmask)[0]
    CW = A[np.ix_(Wl, allN)].astype(np.int64)
    if not (CW.sum(1) == 6).all():
        flags["Wrow6"] += 1
    NN = len(allN)
    recs = []
    for g in range(ncomp):
        G = np.nonzero(lab == g)[0]
        sz = len(G)
        per = [int((grp[G] == i).sum()) for i in range(3)]
        if not (per[0] == per[1] == per[2]):
            flags["LL1"] += 1
        pts = int(((allN[G] >= 1) & (allN[G] <= npts)).sum())
        nG = CW[:, G].sum(1)
        lhs = int(((NN * nG - 6 * sz) ** 2).sum())
        rhs = (k - 14) * sz * (NN - sz) * NN
        if lhs != rhs:
            flags["LL2"] += 1
        recs.append((sz, pts, lhs))
    comp_of = {int(allN[i]): int(lab[i]) for i in range(NN)}
    return sorted(recs), flags, comp_of, allN.tolist()


def analyse_line_m2(adj, L, k, NE, f0):
    """Method 2, Python sets. Same return shape as method 1, plus the cell list."""
    Ls = set(L)
    Ns = [adj[l] - Ls for l in L]
    flags = collections.Counter()
    if any(len(Ni) != k - 2 for Ni in Ns):
        flags["Nsize"] += 1
    Nall = Ns[0] | Ns[1] | Ns[2]
    if len(Nall) != 3 * (k - 2):
        flags["Ndisjoint"] += 1
    nv = len(adj)
    Wl = [w for w in range(nv) if w not in Nall and w not in Ls]
    Wset = set(Wl)
    # cells from the lines through l1 = L[0]
    l1 = L[0]
    cells = []
    seen = set()
    for x in sorted(Ns[0]):
        if x in seen:
            continue
        third = adj[l1] & adj[x]
        if len(third) != 1:
            flags["cellpartner"] += 1
            continue
        y = next(iter(third))
        cell = {x, y}
        for z in (x, y):
            for j in (1, 2):
                nb = adj[z] & Ns[j]
                if len(nb) != 1:
                    flags["cellnb"] += 1
                cell |= nb
        seen |= {x, y}
        cells.append(frozenset(cell))
    if any(len(cl) != 6 for cl in cells) or len(cells) != (k - 2) // 2:
        flags["cellsize"] += 1
    if set().union(*cells) != Nall or sum(len(cl) for cl in cells) != len(Nall):
        flags["cellpart"] += 1
    uf = UF(Nall)
    for x in Nall:
        nb = adj[x] & Nall
        if len(nb) != 3:
            flags["cubic"] += 1
        for y in nb:
            uf.union(x, y)
    comps = collections.defaultdict(set)
    for x in Nall:
        comps[uf.find(x)].add(x)
    for cl in cells:
        if len({uf.find(x) for x in cl}) != 1:
            flags["Cells"] += 1
    m2 = len(NE)
    pts_of_L = []
    for l in L:
        x, y = NE[l - f0]
        pts_of_L += [1 + x, 1 + y]
    if len(set(pts_of_L)) != 6:
        flags["sixpoints"] += 1
    NN = len(Nall)
    recs = []
    comp_of = {}
    for r, G in comps.items():
        for x in G:
            comp_of[x] = r
    for r, G in comps.items():
        sz = len(G)
        per = [len(G & Ns[i]) for i in range(3)]
        if not (per[0] == per[1] == per[2]):
            flags["LL1"] += 1
        pts = sum(1 for q in pts_of_L if comp_of.get(q) == r)
        cnt = collections.Counter()
        for x in G:
            for w in adj[x]:
                if w in Wset:
                    cnt[w] += 1
        lhs = sum((NN * cnt[w] - 6 * sz) ** 2 for w in Wl)
        rhs = (k - 14) * sz * (NN - sz) * NN
        if lhs != rhs:
            flags["LL2"] += 1
        recs.append((sz, pts, lhs))
    return sorted(recs), flags, comp_of, cells


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cache")
    ap.add_argument("out")
    ap.add_argument("--method", type=int, choices=(1, 2), required=True)
    args = ap.parse_args()
    C = pickle.load(open(args.cache, "rb"))
    fails = collections.Counter()
    digest = collections.defaultdict(hashlib.sha256)
    pattern = collections.Counter()      # (graph, kappa_e, nVe, pattern) -> count
    pcomp = collections.Counter()        # (graph, kappa_e, size of comp(p), points in it) at L_u
    nrec = collections.Counter()
    nlines = collections.Counter()
    for ci, c in enumerate(C):
        g = c["graph"]
        m = c["m"]
        npts = 2 * m
        f0 = 1 + 2 * m
        k = 2 * m
        A = full_adj(c)
        if not (A.sum(1) == k).all():
            fails["degree"] += 1
        nrec[g] += 1
        adj = [set(np.nonzero(A[v])[0].tolist()) for v in range(A.shape[0])] if args.method == 2 else None
        lines = far_lines(A, m)
        nlines[g] += len(lines)
        K = [tuple(sorted(t)) for t in c["K"]]
        kdeg = collections.Counter()
        for (i, j) in K:
            kdeg[i] += 1
            kdeg[j] += 1
        NE = c["NE"]
        ptsets = [frozenset(b) for b in NE]
        cache_line = {}
        for L in lines:
            if args.method == 1:
                recs, fl, comp_of, _ = analyse_line_m1(A, L, k, npts, f0)
                cells = None
            else:
                recs, fl, comp_of, cells = analyse_line_m2(adj, L, k, NE, f0)
            fails.update(fl)
            cache_line[L] = (recs, comp_of, cells)
            digest[g].update(repr((ci, L, recs)).encode())
        mu, nu = c["mu"], c["nu"]
        for e in range(m):
            p, pp = 2 * e, 2 * e + 1
            Ve = {f0 + v for v, b in enumerate(ptsets) if p in b or pp in b}
            # F1 formula side
            twin_nu = sum(1 for s in range(m) if s != e and nu[p][2 * s] == 2 * s + 1)
            twin_mu = sum(1 for s in range(m) if s != e and mu[p][2 * s] == 2 * s + 1)
            kap = kdeg[e]
            both = sum(1 for s in range(m) if s != e and nu[p][2 * s] == 2 * s + 1
                       and mu[p][2 * s] == 2 * s + 1)
            if both != kap:
                fails["kappa_cache_vs_star"] += 1
            nLu_formula = 2 * (m - 1) - 2 * twin_nu
            through = [L for L in lines if any(v in Ve for v in L)]
            two = [L for L in through if sum(v in Ve for v in L) == 2]
            if any(sum(v in Ve for v in L) > 2 for L in through):
                fails["F1_three"] += 1
            if len(two) != nLu_formula:
                fails["F1_count"] += 1
            if len(through) != 4 * (m - 1) * (k // 2 - 2) - nLu_formula:
                fails["F1_total"] += 1
            # F1 shape: {p,u} ~ {p', nu_p(u)'} with third vertex in W
            idx = c["idx"]
            expect = set()
            for u in range(2 * m):
                if u in (p, pp) or nu[p][u] == u ^ 1:
                    continue
                z = nu[p][u] ^ 1
                v1 = f0 + idx[tuple(sorted((p, u)))]
                v2 = f0 + idx[tuple(sorted((pp, z)))]
                if not A[v1, v2]:
                    fails["F1_adj"] += 1
                    continue
                w = [int(x) for x in np.nonzero(A[v1] & A[v2])[0]]
                if len(w) != 1 or w[0] in Ve or w[0] < f0:
                    fails["F1_third"] += 1
                    continue
                expect.add(tuple(sorted((v1, v2, w[0]))))
            if expect != set(two):
                fails["F1_set"] += 1
            for L in through:
                recs, comp_of, cells = cache_line[L]
                nve = sum(v in Ve for v in L)
                pat = tuple(recs_ for recs_ in sorted((r[0], r[1]) for r in recs))
                pattern[(g, kap, nve, pat)] += 1
                # STAR: vertices of N(L) that are points or over E_e
                NL = set(comp_of)
                star = sum(1 for x in NL if (1 <= x <= npts) or x in Ve)
                if star != (10 if nve == 2 else 14):
                    fails["STAR"] += 1
                if nve == 2:
                    vp = [v for v in L if v in Ve and p in ptsets[v - f0]]
                    if len(vp) != 1:
                        fails["F1_shape"] += 1
                        continue
                    cp, cpp = comp_of[1 + p], comp_of[1 + pp]
                    if cp != cpp:
                        fails["F2_comp"] += 1
                    if cells is not None:
                        # F2 at the cell level, with l1 = the vertex through p
                        recs2, fl2, comp2, cells2 = analyse_line_m2(
                            adj, (vp[0],) + tuple(v for v in L if v != vp[0]), k, NE, f0)
                        if not any((1 + p) in cl and (1 + pp) in cl for cl in cells2):
                            fails["F2_cell"] += 1
                    size_p = sum(1 for x in comp_of if comp_of[x] == cp)
                    if size_p < 12:
                        fails["F3"] += 1
                    pts_p = sum(1 for x in comp_of if comp_of[x] == cp and 1 <= x <= npts)
                    pcomp[(g, kap, size_p, pts_p)] += 1
        if ci % 40 == 0:
            print(f"[{ci}] {g} lines={len(lines)} fails={dict(fails)}", flush=True)
    out = {
        "method": args.method,
        "records": dict(nrec),
        "far_lines": dict(nlines),
        "fails": dict(fails),
        "digest": {g: h.hexdigest() for g, h in digest.items()},
        "pattern": [[list(k_[:3]) + [list(map(list, k_[3]))], v] for k_, v in sorted(pattern.items())],
        "pcomp": [[list(k_), v] for k_, v in sorted(pcomp.items())],
    }
    json.dump(out, open(args.out, "w"), indent=0)
    print("records", dict(nrec))
    print("far lines", dict(nlines))
    print("fails", dict(fails))
    for g, h in out["digest"].items():
        print("digest", g, h[:16])


if __name__ == "__main__":
    main()
