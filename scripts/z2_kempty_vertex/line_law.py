"""Line law and grids at the vertex level (note 23, leads 1 and 2).  EXPLORED (screen).

For a line L = {l1, l2, l3} of an srg(v, k, 1, 2), N_i = N(l_i) - L, N(L) = N_1 + N_2 + N_3
(3 (k - 2) vertices, each adjacent to exactly one point of L), W_L = the rest, A_N the induced
graph on N(L) (cubic: one partner in its own group, one neighbour in each other group) and C the
W_L x N(L) incidence.  For a component G_c of A_N and w in W_L put n_c(w) = |N(w) & G_c|.

  LL1 (k-general)  every component meets N_1, N_2, N_3 in the same number of vertices;
  LL2 (k-general)  sum_w (|N| n_c(w) - 6 |G_c|)^2 = (k - 14) |G_c| (|N| - |G_c|) |N|;
  LL3 (k = 14)     n_c(w) |N| = 6 |G_c| for every w in W_L (follows from LL2 at k = 14);
                   must fail at k = 22 on every line whose A_N is disconnected.

At the lines {a, 2i, 2i+1} through the fixed vertex:

  BL1 (k-general)  the components of A_N are E_B + {2i, E_B} + {2i+1, E_B} for the blocks B of
                   the graph on the edges j != i with j ~ l iff mu_{2i} or nu_{2i} maps a point
                   of E_j into E_l;
  BL2 (k-general)  the singleton blocks {j} are exactly the kind-2 edge-pairs {i, j}.

Grids (induced K3 x K3) and the involution t:

  GT1 (k-general)  the t-fixed grids are exactly the grids through a, one per kind-2 edge-pair;
  GT2 (k-general)  a grid H not through a has H & tH empty and |H & N(a)| <= 1;
  GT3 (k = 14)     |H & N(a)| = 1 (G3 at a); must fail on some k = 22 grid.
  GT4              #grids = |K| (mod 2) (follows from GT1).
  GT5 (k-general)  for H not through a, the t-fixed edges between H and tH are the edges {p, tp}
                   with p in H & N(a);
  GT6 (k = 14)     the edges between H and tH form a perfect matching (9 edges); must fail at k = 22.

Block unions (note 23, section 3).  For an anchor 2i and a union T of blocks with |T| = 3, put
P_T = the six points of the edges in T, W = far vertices avoiding edge i, khat(v) =
|Phi_{2i}(v) & P_T|, m(v) = #{s in T : 2s in v}.  The k-general sums of the parity count are

  BU1  sum_v [khat(v) = 2] = 15 - 3 = 12     (R2; mu_{2i} preserves P_T)
  BU2  sum_v khat(v) m(v) = 3 * 8 = 24        (R4, R5, R6; mu_{2i}, nu_{2i} preserve P_T)
  BU3  f(o) is even on every orbit o = {v, tv} with e_T(v) + khat(v) + khat(tv) = 3 (the
       block law summed over T, k = 14); at k = 22 the odd f(o) must sit on orbits violating it.

Exact cover mod 2 (lead 3).  INT, A_W C = 2J - C(I + A_N), read mod 2 gives A_W C = C(I + A_N).
Hence

  KC (k-general)   ker_2 C (vectors g on N(L) with C g = 0 mod 2) is invariant under A_N.

This is free of A_W but not linear in the option variables of note 22.

Run:  python3 -I line_law.py CACHE [lines|blocks|grids|kernel|union] [LIMIT_PER_GRAPH]
CACHE is q0_ctl.pkl (363 control involutions).
"""
import pickle
import sys
from collections import Counter, defaultdict


def build_graph(e):
    """Full labelled graph of a cache entry: 0 = a, 1 + p = point p, 1 + 2m + v = far v."""
    m, NE, X = e["m"], e["NE"], e["X"]
    k = 2 * m
    n = 1 + k + len(NE)
    adj = [set() for _ in range(n)]

    def add(x, y):
        adj[x].add(y)
        adj[y].add(x)

    for p in range(k):
        add(0, 1 + p)
        if p % 2 == 0:
            add(1 + p, 2 + p)
    off = 1 + k
    for v, (x, y) in enumerate(NE):
        add(1 + x, off + v)
        add(1 + y, off + v)
    nf = len(NE)
    for v in range(nf):
        row = X[v]
        for w in range(v + 1, nf):
            if row[w]:
                add(off + v, off + w)
    t = [0] + [1 + (p ^ 1) for p in range(k)] + [off + e["flip"][v] for v in range(nf)]
    return adj, t, k


def check_srg(adj, k):
    for x in range(len(adj)):
        assert len(adj[x]) == k
        for y in range(x + 1, len(adj)):
            c = len(adj[x] & adj[y])
            assert c == (1 if y in adj[x] else 2), (x, y, c)


def all_lines(adj):
    out = set()
    for x in range(len(adj)):
        for y in adj[x]:
            if y > x:
                (z,) = adj[x] & adj[y]
                out.add(tuple(sorted((x, y, z))))
    return sorted(out)


def line_data(adj, L):
    """Groups, components of A_N, and n_c(w) for w in W_L."""
    Ls = set(L)
    groups = [adj[l] - Ls for l in L]
    NL = set().union(*groups)
    grp = {}
    for i, g in enumerate(groups):
        for x in g:
            grp[x] = i
    comp, comps = {}, []
    for x in NL:
        if x in comp:
            continue
        c = len(comps)
        stack, members = [x], []
        comp[x] = c
        while stack:
            y = stack.pop()
            members.append(y)
            for z in adj[y] & NL:
                if z not in comp:
                    comp[z] = c
                    stack.append(z)
        comps.append(members)
    W = [w for w in range(len(adj)) if w not in Ls and w not in NL]
    ncw = []
    for w in W:
        cnt = Counter(comp[z] for z in adj[w] & NL)
        ncw.append(cnt)
    return groups, NL, grp, comps, W, ncw


def cmd_lines(D, limit):
    seen = {}
    for e in D:
        seen.setdefault(e["graph"], e)
    fails = Counter()
    for name, e in seen.items():
        adj, t, k = build_graph(e)
        check_srg(adj, k)
        lines = all_lines(adj)
        hist = Counter()
        size_hist = Counter()
        n_ll1 = n_ll2 = n_ll3 = n_ll3_lines = 0
        for L in lines[:limit]:
            groups, NL, grp, comps, W, ncw = line_data(adj, L)
            N = len(NL)
            assert N == 3 * (k - 2)
            hist[len(comps)] += 1
            size_hist[tuple(sorted(len(c) for c in comps))] += 1
            line_fails = False
            for c, members in enumerate(comps):
                prof = Counter(grp[x] for x in members)
                n_ll1 += 1
                if len({prof[0], prof[1], prof[2]}) != 1:
                    fails[f"{name} LL1"] += 1
                g = len(members)
                lhs = sum((N * cnt.get(c, 0) - 6 * g) ** 2 for cnt in ncw)
                rhs = (k - 14) * g * (N - g) * N
                n_ll2 += 1
                if lhs != rhs:
                    fails[f"{name} LL2"] += 1
                for cnt in ncw:
                    n_ll3 += 1
                    if cnt.get(c, 0) * N != 6 * g:
                        fails[f"{name} LL3 (w,c)"] += 1
                        line_fails = True
            if line_fails:
                n_ll3_lines += 1
                fails[f"{name} LL3 lines"] += 1
        print(f"{name}: v={len(adj)} k={k} lines={len(lines)} screened={min(limit, len(lines))} "
              f"LL1 checks={n_ll1} LL2 checks={n_ll2} LL3 checks={n_ll3}")
        print(f"  #components of A_N: {dict(sorted(hist.items()))}")
        print(f"  component sizes: {dict(sorted(size_hist.items()))}")
    print("failures:", dict(sorted(fails.items())) if fails else "none")


def blocks_at(mu, nu, m, i):
    edges = [j for j in range(m) if j != i]
    par = {j: j for j in edges}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    for mm in (mu[2 * i], nu[2 * i]):
        for u, w in mm.items():
            a, b = find(u // 2), find(w // 2)
            if a != b:
                par[a] = b
    out = defaultdict(list)
    for j in edges:
        out[find(j)].append(j)
    return sorted(tuple(sorted(b)) for b in out.values())


def cmd_blocks(D, limit):
    fails = Counter()
    per = Counter()
    sizes = defaultdict(Counter)
    for idx, e in enumerate(D):
        if per[e["graph"]] >= limit:
            continue
        per[e["graph"]] += 1
        adj, t, k = build_graph(e)
        m = e["m"]
        K = {tuple(sorted(c)) for c in e["K"]}
        for i in range(m):
            B = blocks_at(e["mu"], e["nu"], m, i)
            sizes[e["graph"]][tuple(sorted(len(b) for b in B))] += 1
            L = (0, 1 + 2 * i, 2 + 2 * i)
            groups, NL, grp, comps, W, ncw = line_data(adj, L)
            want = set()
            for b in B:
                pts = {1 + p for j in b for p in (2 * j, 2 * j + 1)}
                cset = set(pts)
                for p in pts:
                    cset |= (adj[p] & (groups[1] | groups[2]))
                want.add(frozenset(cset))
            got = {frozenset(c) for c in comps}
            if want != got:
                fails[f"{e['graph']} BL1"] += 1
            singles = {tuple(sorted((i, b[0]))) for b in B if len(b) == 1}
            kin = {c for c in K if i in c}
            if singles != kin:
                fails[f"{e['graph']} BL2"] += 1
    for g, c in sizes.items():
        print(f"{g}: involutions={per[g]} block-size patterns at the lines through a: "
              f"{dict(sorted(c.items()))}")
    print("failures:", dict(sorted(fails.items())) if fails else "none")


def grids(adj):
    out = set()
    for a in range(len(adj)):
        lines, seen = [], set()
        for b in adj[a]:
            if b in seen:
                continue
            (c,) = adj[a] & adj[b]
            seen |= {b, c}
            lines.append((b, c))
        for i in range(len(lines)):
            for j in range(i + 1, len(lines)):
                R, Cc = lines[i], lines[j]
                cells = []
                ok = True
                for x in R:
                    for y in Cc:
                        com = (adj[x] & adj[y]) - {a}
                        if len(com) != 1:
                            ok = False
                            break
                        cells.append(next(iter(com)))
                    if not ok:
                        break
                if not ok:
                    continue
                # rows {x, g(x,y1), g(x,y2)} must be lines, columns likewise
                g = {(x, y): cells[2 * r + s] for r, x in enumerate(R) for s, y in enumerate(Cc)}
                if all(g[(x, Cc[0])] in adj[g[(x, Cc[1])]] for x in R) and \
                        all(g[(R[0], y)] in adj[g[(R[1], y)]] for y in Cc):
                    H = frozenset([a, *R, *Cc, *cells])
                    if len(H) == 9:
                        out.add(H)
    return out


def cmd_grids(D, limit):
    fails = Counter()
    per = Counter()
    stats = defaultdict(Counter)
    cache = {}
    for e in D:
        if per[e["graph"]] >= limit:
            continue
        per[e["graph"]] += 1
        adj, t, k = build_graph(e)
        Na = adj[0]
        Hs = grids(adj)
        K = {tuple(sorted(c)) for c in e["K"]}
        fixed = [H for H in Hs if frozenset(t[x] for x in H) == H]
        through_a = [H for H in Hs if 0 in H]
        if set(fixed) != set(through_a) or len(fixed) != len(K):
            fails[f"{e['graph']} GT1"] += 1
        if len(Hs) % 2 != len(K) % 2:
            fails[f"{e['graph']} GT4"] += 1
        for H in Hs:
            if 0 in H:
                continue
            tH = frozenset(t[x] for x in H)
            meet = len(H & Na)
            stats[e["graph"]][meet] += 1
            if H & tH or meet > 1:
                fails[f"{e['graph']} GT2"] += 1
            if meet != 1:
                fails[f"{e['graph']} GT3"] += 1
            cross = [(x, y) for x in H for y in tH if y in adj[x]]
            fixed_e = {frozenset((x, y)) for x, y in cross if t[x] == y}
            if fixed_e != {frozenset((p, t[p])) for p in H & Na}:
                fails[f"{e['graph']} GT5"] += 1
            degs = Counter(x for x, _ in cross)
            if len(cross) != 9 or any(degs[x] != 1 for x in H):
                fails[f"{e['graph']} GT6"] += 1
        cache.setdefault(e["graph"], (len(Hs), len(K)))
    for g in per:
        print(f"{g}: involutions={per[g]} grids={cache[g][0]} |K|={cache[g][1]} "
              f"|H & N(a)| over grids not through a: {dict(sorted(stats[g].items()))}")
    print("failures:", dict(sorted(fails.items())) if fails else "none")


def gf2_kernel(rows, ncols):
    """Basis of {g : <r, g> = 0 for every row r}, rows and g as int bit masks."""
    piv = {}
    for r in rows:
        for c, (pr) in list(piv.items()):
            if (r >> c) & 1:
                r ^= pr
        if r:
            c = (r & -r).bit_length() - 1
            for c2 in list(piv):
                if (piv[c2] >> c) & 1:
                    piv[c2] ^= r
            piv[c] = r
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        g = 1 << f
        for c, r in piv.items():
            if (r >> f) & 1:
                g |= 1 << c
        basis.append(g)
    return basis


def cmd_kernel(D, limit):
    seen = {}
    for e in D:
        seen.setdefault(e["graph"], e)
    fails = Counter()
    extra = Counter()
    for name, e in seen.items():
        adj, t, k = build_graph(e)
        dims = Counter()
        n = 0
        for L in all_lines(adj)[:limit]:
            groups, NL, grp, comps, W, ncw = line_data(adj, L)
            cols = sorted(NL)
            ci = {z: i for i, z in enumerate(cols)}
            rows = [sum(1 << ci[z] for z in adj[w] & NL) for w in W]
            basis = gf2_kernel(rows, len(cols))
            dims[len(basis)] += 1
            n += 1
            # C 1_G = mu = 2 for each group G, so the group span lies in ker_2 C; is it all of it?
            gm = {}
            for z in cols:
                gm[grp[z]] = gm.get(grp[z], 0) | (1 << ci[z])
            span = {0}
            for m in gm.values():
                span |= {x ^ m for x in span}
            if not all(g in span for g in basis):
                extra[name] += 1
            for g in basis:
                h = 0
                for z in cols:
                    if (g >> ci[z]) & 1:
                        for y in adj[z] & NL:
                            h ^= 1 << ci[y]
                if any(bin(r & h).count("1") & 1 for r in rows):
                    fails[f"{name} KC"] += 1
        print(f"{name}: lines={n} dim ker_2 C histogram {dict(sorted(dims.items()))} "
              f"lines with kernel beyond the group span {extra[name]}")
    print("failures:", dict(sorted(fails.items())) if fails else "none")


def cmd_union(D, limit):
    from itertools import combinations
    fails = Counter()
    per = Counter()
    cases = Counter()
    odd = Counter()
    for e in D:
        if per[e["graph"]] >= limit:
            continue
        per[e["graph"]] += 1
        adj, t, k = build_graph(e)
        m, NE = e["m"], e["NE"]
        off = 1 + k
        far = {frozenset(xy): off + v for v, xy in enumerate(NE)}
        for i in range(m):
            B = blocks_at(e["mu"], e["nu"], m, i)
            Ts = set()
            for r in range(1, len(B) + 1):
                for sel in combinations(B, r):
                    T = tuple(sorted(j for b in sel for j in b))
                    if len(T) == 3:
                        Ts.add(T)
            if not Ts:
                continue
            p = 2 * i
            W = [off + v for v, (x, y) in enumerate(NE) if x // 2 != i and y // 2 != i]
            phi = {w: {z for z in range(k) if z // 2 != i and far[frozenset((p, z))] in adj[w]}
                   for w in W}
            for T in Ts:
                cases[e["graph"]] += 1
                PT = {z for j in T for z in (2 * j, 2 * j + 1)}
                pts = {w: set(NE[w - off]) for w in W}
                kh = {w: len(phi[w] & PT) for w in W}
                mm = {w: sum(1 for z in pts[w] if z in PT and z % 2 == 0) for w in W}
                if sum(kh[w] == 2 for w in W) != 12:
                    fails[f"{e['graph']} BU1"] += 1
                if sum(kh[w] * mm[w] for w in W) != 24:
                    fails[f"{e['graph']} BU2"] += 1
                for w in W:
                    tw = t[w]
                    if tw < w:
                        continue
                    eT = len(pts[w] & PT)
                    e3 = eT == 2 and mm[w] in (0, 2)
                    f = (not e3) + sum((kh[u] == 2) + kh[u] * mm[u] for u in (w, tw))
                    if f % 2:
                        odd[e["graph"]] += 1
                        if eT + kh[w] + kh[tw] == 3:
                            fails[f"{e['graph']} BU3"] += 1
    for g in per:
        print(f"{g}: involutions={per[g]} (anchor, T) cases={cases[g]} odd f(o)={odd[g]}")
    print("failures:", dict(sorted(fails.items())) if fails else "none")


def main():
    D = pickle.load(open(sys.argv[1], "rb"))
    mode = sys.argv[2] if len(sys.argv) > 2 else "lines"
    limit = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
    {"lines": cmd_lines, "blocks": cmd_blocks, "grids": cmd_grids, "kernel": cmd_kernel,
     "union": cmd_union}[mode](D, limit)


if __name__ == "__main__":
    main()
