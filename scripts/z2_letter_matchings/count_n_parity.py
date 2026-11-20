"""Prompt 47: Counter of (graph, kappa_e, kappa_f, n_e(P_T), n_f(P_T)) over the H2 pieces (read only).

  python3 -I -B count_n_parity.py [H2_PIECES_DIR]
"""
import glob
import json
import os
import sys
from collections import Counter

D = sys.argv[1] if len(sys.argv) > 1 else "/Users/antoniomachuca/conway_scratch/letter_matchings_p47/h2/pieces"
c = Counter()
for fn in sorted(glob.glob(os.path.join(D, "*.jsonl"))):
    for L in open(fn):
        r = json.loads(L)
        c[(r["graph"], r["kappa_e"], r["kappa_f"], r["n_e"], r["n_f"])] += 1
for k in sorted(c, key=str):
    print(k, "->", c[k])
print("odd n_e or n_f:", sum(v for k, v in c.items() if k[3] % 2 or k[4] % 2), "of", sum(c.values()))
