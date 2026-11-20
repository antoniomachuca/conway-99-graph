"""Prompt 48 §9: list every number >= 10 in note 62 and whether it occurs in an output file of S/
(2026-11-06). Numbers not found are printed for a manual check (derived figures, note numbers).

  python3 -I -B check_note62.py NOTE
"""
import os
import re
import sys

S = os.path.expanduser("~/conway_scratch/triangle_prop_p48")
text = ""
for root, _, files in os.walk(S):
    for f in files:
        if f.endswith((".out", ".md")):
            text += open(os.path.join(root, f)).read()
found = set(re.findall(r"\d+", text))
note = open(sys.argv[1]).read()
nums = sorted({n.replace(",", "") for n in re.findall(r"\d[\d,]*\d|\d", note)}, key=int)
miss = [n for n in nums if int(n) >= 10 and n not in found]
print("numbers >= 10 in note:", sum(int(n) >= 10 for n in nums), " not in any S/*.out or candidates.md:", len(miss))
print(" ".join(miss))
