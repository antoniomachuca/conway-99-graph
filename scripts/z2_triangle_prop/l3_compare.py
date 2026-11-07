"""Prompt 48, lead 3: compare dp.json (method A) and tensor.json (method B) entry by entry, and list
the (K-type, n6, n42, n222) classes with zero survivors (2026-11-06).

  python3 -I -B l3_compare.py [DIR]
"""
import json
import os
import sys
from math import comb

D = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser("~/conway_scratch/triangle_prop_p48/l3")
A = json.load(open(os.path.join(D, "dp.json")))
B = json.load(open(os.path.join(D, "tensor.json")))
assert A["space_direct"] == B["space_formula"]
assert A["surv_bp"] == B["surv_bp"] and A["surv_bp_nap"] == B["surv_bp_nap"]
assert set(A["types"]) == set(B["types"]), (sorted(A["types"]), sorted(B["types"]))
bad, zero, classes = 0, [], 0
for name, ra in sorted(A["types"].items()):
    rb = B["types"][name]
    for key in ("labelled", "iso", "bp_survivors", "allpairs_bp"):
        bad += ra[key] != rb[key]
    pa, pb = ra["by_pattern"], rb["by_pattern"]
    keys = set(pa) | set(pb)
    iso = ra["iso"]
    for k in keys:
        bad += pa.get(k, 0) != pb.get(k, 0)
    # every (n6, n42, n222) with n6+n42+n222 = iso
    for n2 in range(iso + 1):
        for n1 in range(iso + 1 - n2):
            k = str((iso - n1 - n2, n1, n2))
            classes += 1
            v = pa.get(k, 0)
            if name == "empty" and k == str((0, 0, 7)):
                v -= ra["allpairs_bp"]
            space = comb(iso, n1 + n2) * comb(n1 + n2, n2) * 15 ** (n1 + n2)
            if v == 0:
                zero.append((name, k, space))
print("entry disagreements A vs B:", bad)
print("classes (K-type, n6, n42, n222):", classes, " with zero survivors after bp and noAllPairs:", len(zero))
for z in zero:
    print("  zero:", z)
e = A["types"]["empty"]["by_pattern"]
print("K empty, survivors by (n6, n42, n222), with the class size before bp:")
for k in sorted(e, key=lambda s: eval(s)):
    n0, n1, n2 = eval(k)
    space = comb(7, n1 + n2) * comb(n1 + n2, n2) * 15 ** (n1 + n2)
    print(f"  {k}: {e[k]} of {space}")
