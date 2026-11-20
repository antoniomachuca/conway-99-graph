"""Prompt 47: sum the per-orbit involution counts in inv_<g>.pkl info (orbit size, rep, |Stab|, #inv, #twin)."""
import pickle
D = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/cache"
for name in ("Gamma'", "Gamma3", "Gamma4"):
    adj, res, info = pickle.load(open(f"{D}/inv_{name}.pkl", "rb"))
    print(name, "orbits", len(info), "vertices", sum(o[0] for o in info),
          "orbits with an involution", [(o[0], o[3], o[4]) for o in info if o[3]],
          "vertices covered", sum(o[0] for o in info if o[3]))
