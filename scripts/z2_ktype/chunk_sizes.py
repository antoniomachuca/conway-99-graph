"""Leaf and node counts of the pruned K-graph tree per prefix chunk (no solver)."""
import sys
sys.path.insert(0, "scripts/z2_ktype")
import estimate_canon as ec  # runs the full enumeration on import
from collections import Counter
for k in (6, 11):
    cnt = Counter(tuple(g[:k]) for g in ec.leaves)
    sizes = sorted(cnt.values(), reverse=True)
    print("prefix", k, "chunks", len(cnt), "max", sizes[:5], "min", sizes[-3:])
