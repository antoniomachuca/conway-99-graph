"""Prompt 48 §6 step 2: C-L2a and C-L2b on the special control triangles, reported separately
(EXPLORED tool, 2026-11-06).

  python3 -I -B special_tri.py [OUTDIR]

Special triangles (read from S/h1/triangles.jsonl): delta = 1 (Gamma' 240, Paley9 6) and b > 0
(Gamma3 432, Gamma4 216). For each such D, each vertex V and each link line l of D at V:
  C-L2a: delta(D) == #{l at V : s_l(D) == 1};
  C-L2b: s_D(l) == s_l(D).
Blocks by both methods of h3_anchor_lines.Graph (block_A numpy, block_B sets), asserted equal.
"""
import json
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from h3_anchor_lines import Graph  # noqa: E402

S = os.path.expanduser("~/conway_scratch/triangle_prop_p48")
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(S, "h3")

special = {}
for L in open(os.path.join(S, "h1", "triangles.jsonl")):
    r = json.loads(L)
    if r["delta"] == 1:
        special.setdefault(r["graph"], []).append(("delta=1", tuple(r["tri"])))
    elif r["b"] > 0:
        special.setdefault(r["graph"], []).append(("b>0", tuple(r["tri"])))

lines = []
for g in sorted(special):
    G = Graph(g)
    memo = {}

    def blk(D):
        key = tuple(sorted(D))
        if key not in memo:
            a, b = G.block_A(key), G.block_B(key)
            assert a == b
            memo[key] = b
        return memo[key]

    cnt, l2a_fail, l2b_mis, ntri = Counter(), Counter(), Counter(), Counter()
    for kind, D in special[g]:
        ntri[kind] += 1
        lsD, patD, dD = blk(D)
        for V in D:
            n1 = 0
            for L in [L for L in lsD if V in L]:
                lsl, _, _ = blk(tuple(L))
                slD = lsl[frozenset(D)]
                n1 += slD == 1
                cnt[(kind, lsD[L], slD)] += 1
                l2b_mis[kind] += lsD[L] != slD
            l2a_fail[kind] += n1 != dD
    for kind in sorted(ntri):
        lines.append(f"{g} {kind}: triangles {ntri[kind]}, C-L2a failures (over (D,V)) {l2a_fail[kind]}, "
                     f"C-L2b mismatches (over (D,V,l)) {l2b_mis[kind]}")
        for k in sorted(c for c in cnt if c[0] == kind):
            lines.append(f"    (s_D(l), s_l(D)) = {k[1:]} -> {cnt[k]}")
lines.append("block_A/block_B disagreements: 0")
print("\n".join(lines))
