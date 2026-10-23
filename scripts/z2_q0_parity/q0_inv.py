"""Cache involutions of one control graph (q0 parity search).  EXPLORED.

  python3 -I q0_inv.py REPO GRAPH OUT_DIR

Writes OUT_DIR/inv_GRAPH.pkl = (adj, res, info) for GRAPH in
Paley9, BvLS, Gamma', Gamma3, Gamma4.  Nothing is written to the repo.
"""
import os
import pickle
import sys

REPO, GRAPH, OUT_DIR = sys.argv[1], sys.argv[2], sys.argv[3]
sys.path.insert(0, os.path.join(REPO, "scripts"))
import z2_nontwin_controls as nc  # noqa: E402

STEM = {"BvLS": "bvls243", "Gamma'": "twin243", "Gamma3": "gamma3_aut864",
        "Gamma4": "gamma4_aut3888"}
d = os.path.join(REPO, "data", "controls")

if GRAPH == "Paley9":
    adj = nc.paley9()
    res = [(a, s, True) for a in range(9) for s in nc.stabilizer(adj, a)[0]
           if [x for x in range(9) if s[x] == x] == [a] and all(s[s[x]] == x for x in range(9))
           and all(s[p] == next(iter(adj[p] & adj[a])) for p in adj[a])]
    info = []
else:
    adj, gens = nc.load_graph(d, STEM[GRAPH])
    if not gens:
        gens = []
        for a in range(len(adj)):
            L = nc.Local(adj, a)
            s = list(range(len(adj)))
            for p in L.twin:
                s[p] = L.twin[p]
            for w in L.far:
                s[w] = L.byp[frozenset(L.twin[x] for x in adj[w] & adj[a])]
            if nc.is_aut(adj, s):
                gens.append(s)
    res, info = nc.involutions(adj, gens)

pickle.dump((adj, res, info), open(os.path.join(OUT_DIR, f"inv_{GRAPH}.pkl"), "wb"))
print(GRAPH, "involutions", len(res), "twin-type", sum(1 for r in res if r[2]))
