"""Prompt 47: print the keys and shapes of the control pickle (one record per graph)."""
import pickle
from collections import Counter
PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"
data = pickle.load(open(PKL, "rb"))
print("records", len(data), Counter(c["graph"] for c in data))
seen = set()
for c in data:
    if c["graph"] in seen:
        continue
    seen.add(c["graph"])
    print(c["graph"], {k: (type(v).__name__, (len(v) if hasattr(v, "__len__") else v)) for k, v in c.items()})
