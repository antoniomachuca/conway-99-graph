"""Prompt 47: print the layout of the cached involution files inv_<graph>.pkl (read only)."""
import pickle
D = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/cache"
for name in ("Paley9", "BvLS", "Gamma'", "Gamma3", "Gamma4"):
    adj, res, info = pickle.load(open(f"{D}/inv_{name}.pkl", "rb"))
    print(name, type(adj).__name__, len(adj), type(adj[0]).__name__, "res", len(res),
          "twin", sum(1 for r in res if r[2]), "a-values", len({r[0] for r in res}),
          "twin a-values", len({r[0] for r in res if r[2]}), "t type", type(res[0][1]).__name__,
          "info", str(info)[:150])
