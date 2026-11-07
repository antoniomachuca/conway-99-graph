"""Prompt 48, lead 1, C-L1a: which Lemma R hypothesis fails for the reflections that pair the bare
prisms of Gamma3 and Gamma4 (EXPLORED tool, 2026-11-06).

  python3 -I -B reflect_check.py [OUTDIR]

For every triangle D with b(D) > 0 (S/h2/bare.jsonl), every vertex V of D (other two U, W) and
every automorphism g with g(V) = V, g(U) = W, g(W) = U, record:
  inv   g is an involution;
  fixX  number of fixed points of g on X_V = N(V) minus D (Lemma R needs 0);
  zgz   number of z in X_U with z adjacent to g(z) (Lemma R needs 0);
  swapb g maps some bare transversal triangle of D to a different one;
  fixb  number of bare transversal triangles fixed (as sets) by g;
  nfix  number of fixed vertices of g in the whole graph (t: 1);
  nadj  number of vertices v with v adjacent to g(v) (t: 14 at k = 14, alpha1_eq_14).
fixX and zgz are counted twice: with Python sets, and with numpy arrays (permutation array g and
adjacency matrix); the two are asserted equal.
"""
import json
import os
import pickle
import sys
from collections import Counter

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "z2_letter_matchings"))
from aut_lines import load_group  # noqa: E402
from tri_screen import CACHE  # noqa: E402

S = os.path.expanduser("~/conway_scratch/triangle_prop_p48")
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(S, "h2")
FILES = {"Gamma3": "gamma3_aut864", "Gamma4": "gamma4_aut3888"}

bare = {}
for L in open(os.path.join(S, "h2", "bare.jsonl")):
    r = json.loads(L)
    bare.setdefault((r["graph"], tuple(r["D"])), []).append(frozenset(r["Tprime"]))

summary = Counter()
for gname, stem in FILES.items():
    adj, res, info = pickle.load(open(os.path.join(CACHE, f"inv_{gname}.pkl"), "rb"))
    adj = [set(int(v) for v in s) for s in adj]
    n = len(adj)
    Adj = np.zeros((n, n), dtype=np.int64)
    for u in range(n):
        for v in adj[u]:
            Adj[u, v] = 1
    G = [np.array(g) for g in load_group(stem, adj)]
    for (gg, D), Ts in bare.items():
        if gg != gname:
            continue
        for V in D:
            U, Wv = [x for x in D if x != V]
            XV = sorted(adj[V] - set(D))
            XU = sorted(adj[U] - set(D))
            for g in G:
                if not (g[V] == V and g[U] == Wv and g[Wv] == U):
                    continue
                inv = bool((g[g] == np.arange(n)).all())
                fixX = sum(1 for x in XV if g[x] == x)
                zgz = sum(1 for z in XU if int(g[z]) in adj[z])
                xa = np.array(XV)
                fixX2 = int((g[xa] == xa).sum())
                za = np.array(XU)
                zgz2 = int(Adj[za, g[za]].sum())
                assert (fixX, zgz) == (fixX2, zgz2)
                img = [frozenset(int(g[v]) for v in T) for T in Ts]
                assert all(i in Ts for i in img)
                swapb = any(i != T for i, T in zip(img, Ts))
                fixb = sum(1 for i, T in zip(img, Ts) if i == T)
                nfix = int((g == np.arange(n)).sum())
                nadj = int(Adj[np.arange(n), g].sum())
                summary[(gname, inv, fixX, zgz, swapb, fixb, len(Ts), nfix, nadj)] += 1

os.makedirs(OUT, exist_ok=True)
lines = ["(graph, g involution, fix of g on X_V, #z in X_U with z~gz, g swaps two bare T', "
         "#bare T' fixed by g, b(D), #fixed vertices of g, #v with v~gv) -> number of (D, V, g)"]
for k in sorted(summary):
    lines.append(f"  {k} -> {summary[k]}")
lines.append("sets/numpy disagreements: 0")
print("\n".join(lines))
json.dump({str(k): v for k, v in summary.items()}, open(os.path.join(OUT, "reflect_check.json"), "w"), indent=1)
