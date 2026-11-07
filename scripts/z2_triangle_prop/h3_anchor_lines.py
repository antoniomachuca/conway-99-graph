"""H3 anchor-line screen (prompt 48, lead 3), 2026-11-06. Mechanical; no interpretation.

  python3 -I -B h3_anchor_lines.py <graph> [lo:hi]   one graph, optionally a range of res indices
  python3 -I -B h3_anchor_lines.py merge              print the summary of all records in anchor_lines.jsonl

Input: CACHE/inv_<graph>.pkl = (adj, res, info); adj = neighbour sets, res = [(a, t, twin)].
Triangle invariants (method A numpy and method B sets/union-find, asserted equal): link lines of a
triangle D at its vertices, blocks, pattern, delta (rook_count, and blocks with s = 1), fix (direct
count), b = fix - 2 delta.
Per involution (a, t) and anchor e = {a, p, t[p]} (p < t[p]): labels K/A/B/Z of the other anchors
from mu and nu on X_a, Lemma T checks, the link lines of e at p and t[p] with their triangle
invariants, and L2a.
A run appends one JSON record per (involution, anchor) to OUT/anchor_lines.jsonl (only after the
whole range is computed) and writes OUT/h3_<graph>[_lo-hi].out. Merge mode prints the summary of
all records; redirect it to OUT/h3.out.
"""
import json
import os
import pickle
import sys
from collections import Counter

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "z2_letter_matchings")))
from tri_screen import CACHE, comp_A, rook_count  # noqa: E402

OUT = "/Users/antoniomachuca/conway_scratch/triangle_prop_p48/h3"
GRAPHS = ("Paley9", "BvLS", "Gamma'", "Gamma3", "Gamma4")
JSONL = os.path.join(OUT, "anchor_lines.jsonl")


class Graph:
    def __init__(self, name):
        adj, res, _info = pickle.load(open(os.path.join(CACHE, f"inv_{name}.pkl"), "rb"))
        self.name = name
        self.adj = [set(int(v) for v in s) for s in adj]
        n = self.n = len(self.adj)
        k = self.k = len(self.adj[0])
        assert all(len(s) == k for s in self.adj)
        Adj = self.Adj = np.zeros((n, n), dtype=np.int64)
        for u in range(n):
            for v in self.adj[u]:
                Adj[u, v] = 1
        assert (Adj == Adj.T).all() and not np.diag(Adj).any()
        assert (Adj @ Adj + Adj - (k - 2) * np.eye(n, dtype=np.int64) == 2).all()
        self.invs = []
        for a, t, _twin in res:
            a = int(a)
            t = [int(v) for v in t]
            assert all(t[t[v]] == v for v in range(n))
            assert [v for v in range(n) if t[v] == v] == [a]
            assert all(t[v] in self.adj[t[u]] for u in range(n) for v in self.adj[u])
            for x in self.adj[a]:
                assert (self.adj[x] & self.adj[a]) == {t[x]}
            self.invs.append((a, t))
        self.cache = {}
        self.ab_dis = 0

    # ---- method A: numpy adjacency, lines joined by closure of a boolean matrix ----
    def block_A(self, D):
        adj, Adj = self.adj, self.Adj
        lines = []
        for V in D:
            Xv = np.array([int(y) for y in np.nonzero(Adj[V])[0] if int(y) not in D], dtype=np.int64)
            sub = Adj[np.ix_(Xv, Xv)]
            assert (sub.sum(axis=1) == 1).all()
            partner = Xv[np.argmax(sub, axis=1)]
            for x, y in zip(Xv.tolist(), partner.tolist()):
                if x < y:
                    lines.append((V, (V, x, y)))
        assert len(lines) == 3 * (self.k - 2) // 2
        L = len(lines)
        M = np.zeros((L, L), dtype=np.int64)
        for i, (Vi, li) in enumerate(lines):
            ui = [w for w in li if w != Vi]
            for j, (Vj, lj) in enumerate(lines):
                if Vj == Vi:
                    continue
                wj = [w for w in lj if w != Vj]
                M[i, j] = int(Adj[np.ix_(ui, wj)].any())
        R = ((M + np.eye(L, dtype=np.int64)) > 0).astype(np.int64)
        while True:
            R2 = ((R @ R) > 0).astype(np.int64)
            if np.array_equal(R2, R):
                break
            R = R2
        blocks, seen = [], set()
        for i in range(L):
            members = tuple(int(j) for j in np.nonzero(R[i])[0])
            if members not in seen:
                seen.add(members)
                blocks.append(members)
        assert sum(len(b) for b in blocks) == L
        line_s, sv = {}, []
        for members in blocks:
            cnt = Counter(lines[j][0] for j in members)
            vals = {cnt.get(V, 0) for V in D}
            assert len(vals) == 1 and 0 not in vals
            s = vals.pop()
            sv.append(s)
            for j in members:
                line_s[frozenset(lines[j][1])] = s
        return line_s, tuple(sorted(sv)), rook_count(adj, *D)

    # ---- method B: Python sets and union-find ----
    def block_B(self, D):
        adj = self.adj
        lines = []
        for V in D:
            Xv = adj[V] - set(D)
            for x in Xv:
                nb = adj[x] & Xv
                assert len(nb) == 1
                (y,) = nb
                if x < y:
                    lines.append((V, frozenset((V, x, y))))
        assert len(lines) == 3 * (self.k - 2) // 2
        L = len(lines)
        parent = list(range(L))

        def find(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        for i in range(L):
            Vi, li = lines[i]
            ui = li - {Vi}
            for j in range(i + 1, L):
                Vj, lj = lines[j]
                if Vj == Vi:
                    continue
                wj = lj - {Vj}
                if any(adj[u] & wj for u in ui):
                    parent[find(i)] = find(j)
        groups = {}
        for i in range(L):
            groups.setdefault(find(i), []).append(i)
        line_s, sv = {}, []
        for g in groups.values():
            cnt = Counter(lines[j][0] for j in g)
            vals = {cnt.get(V, 0) for V in D}
            assert len(vals) == 1 and 0 not in vals
            s = vals.pop()
            sv.append(s)
            for j in g:
                line_s[lines[j][1]] = s
        delta = sum(1 for s in sv if s == 1)
        return line_s, tuple(sorted(sv)), delta

    def tri(self, D):
        key = frozenset(D)
        if key in self.cache:
            return self.cache[key]
        D = tuple(sorted(int(v) for v in D))
        A, B, C = D
        assert B in self.adj[A] and C in self.adj[A] and C in self.adj[B]
        lsA, patA, dA = self.block_A(D)
        lsB, patB, dB = self.block_B(D)
        if not (lsA == lsB and patA == patB and dA == dB):
            self.ab_dis += 1
            raise AssertionError(f"method A/B mismatch at triangle {D}")
        XA = self.adj[A] - {B, C}
        XB = self.adj[B] - {A, C}
        XC = self.adj[C] - {A, B}
        fix = 0
        for P in XA:
            for Q in XB & self.adj[P]:
                fix += len(XC & self.adj[P] & self.adj[Q])
        info = dict(delta=dB, pattern=patB, fix=fix, b=fix - 2 * dB, line_s=lsB)
        self.cache[key] = info
        return info


def mu_nu(G, t, a, Xa, P):
    """F, G, mu, nu on X_a for the choice P (P' = t[P])."""
    Pp = t[P]
    F, Gd = {}, {}
    for x in Xa:
        f = (G.adj[x] & G.adj[P]) - {a}
        g = (G.adj[x] & G.adj[Pp]) - {a}
        assert len(f) == 1 and len(g) == 1
        F[x] = next(iter(f))
        Gd[x] = next(iter(g))
    mu, nu = {}, {}
    for x in Xa:
        cm = [y for y in Xa if y != x and F[y] in G.adj[F[x]]]
        cn = [y for y in Xa if Gd[t[y]] in G.adj[F[x]]]
        assert len(cm) == 1 and len(cn) == 1
        mu[x] = cm[0]
        nu[x] = cn[0]
    for x in Xa:
        assert mu[x] != x and mu[mu[x]] == x and nu[x] != x and nu[nu[x]] == x
    return F, Gd, mu, nu


def label(mu, nu, q, tq):
    m = mu[q] == tq
    n_ = nu[q] == tq
    if m and n_:
        return "K"
    if m:
        return "A"
    if n_:
        return "B"
    return "Z"


def process(G, idx, a, t):
    recs = []
    for p in sorted(G.adj[a]):
        tp = t[p]
        if not p < tp:
            continue
        e = tuple(sorted((a, p, tp)))
        ei = G.tri(e)
        Xa = sorted(G.adj[a] - {p, tp})
        assert len(Xa) == G.k - 2
        F_p, G_p, mu_p, nu_p = mu_nu(G, t, a, Xa, p)
        _, _, mu_t, nu_t = mu_nu(G, t, a, Xa, tp)
        cnt = Counter()
        for q in Xa:
            tq = t[q]
            if not q < tq:
                continue
            labs = set()
            for mu, nu in ((mu_p, nu_p), (mu_t, nu_t)):
                l1 = label(mu, nu, q, tq)
                l2 = label(mu, nu, tq, q)
                assert l1 == l2
                labs.add(l1)
            assert len(labs) == 1
            cnt[labs.pop()] += 1
        kappa, alpha, beta, zeta = cnt["K"], cnt["A"], cnt["B"], cnt["Z"]
        perm = comp_A(G.Adj, a, p, tp)
        assert set(perm) == set(Xa)
        fixA = sum(1 for y in perm if perm[y] == y)
        fixB = sum(1 for x in Xa if F_p[x] in G.adj[G_p[x]])
        lt_fix = (fixA == fixB) and (fixB == 2 * (kappa + beta))
        lt_delta = ei["delta"] == kappa
        lt_b = ei["b"] == 2 * beta
        per_l, l2a = [], []
        for P in (p, tp):
            ls_P = [L for L in ei["line_s"] if P in L]
            assert len(ls_P) == (G.k - 2) // 2
            n_s1 = 0
            for L in ls_P:
                u, w = sorted(L - {P})
                li = G.tri((P, u, w))
                assert frozenset(e) in li["line_s"]
                s_l_e = li["line_s"][frozenset(e)]
                s_e_l = ei["line_s"][L]
                tl = G.tri((t[P], t[u], t[w]))
                per_l.append(dict(
                    P=P, l=sorted(L), delta_l=li["delta"], pattern_l=list(li["pattern"]),
                    b_l=li["b"], s_l_e=s_l_e, s_e_l=s_e_l,
                    same_delta=tl["delta"] == li["delta"],
                    same_pattern=tl["pattern"] == li["pattern"]))
                n_s1 += int(s_l_e == 1)
            l2a.append(ei["delta"] == n_s1)
        recs.append(dict(
            graph=G.name, inv=idx, a=a, e=list(e), delta=ei["delta"], pattern=list(ei["pattern"]),
            fix=ei["fix"], b=ei["b"], kappa=kappa, alpha=alpha, beta=beta, zeta=zeta,
            fixA=fixA, fixB=fixB, lt_fix=lt_fix, lt_delta=lt_delta, lt_b=lt_b,
            l2a=l2a, lines=per_l, ab_dis=G.ab_dis))
    return recs


def load_jsonl():
    if not os.path.exists(JSONL):
        return []
    with open(JSONL) as f:
        return [json.loads(x) for x in f if x.strip()]


def summarize(recs):
    out = []
    graphs = [g for g in GRAPHS if any(r["graph"] == g for r in recs)]
    pairs = Counter(r["graph"] for r in recs)
    for g in graphs:
        invs = len({r["inv"] for r in recs if r["graph"] == g})
        out.append(f"graph {g}: involutions {invs}, (involution, anchor) pairs {pairs[g]}")
    lab = Counter((r["graph"], r["kappa"], r["alpha"], r["beta"], r["zeta"]) for r in recs)
    out.append("LABELS (graph, kappa, alpha, beta, zeta) -> pairs")
    for key in sorted(lab):
        out.append(f"  {key} -> {lab[key]}")
    for g in graphs:
        rg = [r for r in recs if r["graph"] == g]
        out.append(
            f"LEMMA T failures {g} (of {len(rg)}): fixA==fixB==2(kappa+beta): "
            f"{sum(not r['lt_fix'] for r in rg)}; delta(e)==kappa: {sum(not r['lt_delta'] for r in rg)}; "
            f"b(e)==2beta: {sum(not r['lt_b'] for r in rg)}")
    for g in graphs:
        rg = [r for r in recs if r["graph"] == g]
        out.append(f"L2a failures {g} (of {2 * len(rg)} P-checks): "
                   f"{sum(not x for r in rg for x in r['l2a'])}")
    top = Counter((r["graph"], r["delta"], tuple(r["pattern"]), x["delta_l"], tuple(x["pattern_l"]))
                  for r in recs for x in r["lines"])
    nrec = sum(len(r["lines"]) for r in recs)
    out.append(f"(graph, delta(e), pattern(e), delta(l), pattern(l)) -> count, per link-line record; "
               f"top 40 of {len(top)} keys ({nrec} records):")
    for key, c in sorted(top.items(), key=lambda kv: (-kv[1], str(kv[0])))[:40]:
        out.append(f"  {key} -> {c}")
    se = Counter((r["graph"], x["s_e_l"], x["s_l_e"]) for r in recs for x in r["lines"])
    out.append("(graph, s_e(l), s_l(e)) -> count")
    for key in sorted(se):
        out.append(f"  {key} -> {se[key]}")
    for g in graphs:
        xs = [x for r in recs if r["graph"] == g for x in r["lines"]]
        out.append(f"same_delta False {g}: {sum(not x['same_delta'] for x in xs)} of {len(xs)}; "
                   f"same_pattern False {g}: {sum(not x['same_pattern'] for x in xs)}")
    out.append(f"A/B disagreements: {sum(r['ab_dis'] for r in recs)}")
    return out


def run(name, lo, hi):
    G = Graph(name)
    hi = len(G.invs) if hi is None else min(hi, len(G.invs))
    rng = set(range(lo, hi))
    done = {r["inv"] for r in load_jsonl() if r["graph"] == name}
    if done & rng:
        raise SystemExit(f"records for {name} already present at inv {sorted(done & rng)[:5]}")
    recs = []
    for idx in range(lo, hi):
        a, t = G.invs[idx]
        recs.extend(process(G, idx, a, t))
    os.makedirs(OUT, exist_ok=True)
    with open(JSONL, "a") as f:
        for r in recs:
            f.write(json.dumps(r, sort_keys=True) + "\n")
    suffix = "" if (lo == 0 and hi == len(G.invs)) else f"_{lo}-{hi}"
    lines = [f"run {name} inv [{lo},{hi}) of {len(G.invs)}"] + summarize(recs)
    with open(os.path.join(OUT, f"h3_{name}{suffix}.out"), "w") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))


def main(argv):
    if argv and argv[0] == "merge":
        print("\n".join(summarize(load_jsonl())))
        return
    name = argv[0]
    assert name in GRAPHS, name
    lo, hi = 0, None
    if len(argv) > 1:
        lo, hi = (int(x) for x in argv[1].split(":"))
    run(name, lo, hi)


if __name__ == "__main__":
    main(sys.argv[1:])
