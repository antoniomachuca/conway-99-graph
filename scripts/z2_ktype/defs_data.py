"""Print the small data tables of Conway/Z2KTypeDefs.lean (tmaxL, prefixes, repIdx). No solver."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import estimate_canon as ec

tmax = []
for c in range(21):
    row = []
    for a in range(c):
        for b in range(a + 1, c):
            for i in range(7):
                if all(i in (ec.E1[d], ec.E2[d]) for d in (a, b, c)):
                    row.append((i, a, b))
    tmax.append(row)
assert sum(len(r) for r in tmax) == 140
print("def tmaxL : List (List (Nat × Nat × Nat)) :=")
print("  [" + ",\n   ".join("[" + ", ".join(f"({i}, {a}, {b})" for i, a, b in r) + "]" for r in tmax) + "]")

seen = []
for g in ec.leaves:
    p = tuple(g[:6])
    if p not in seen:
        seen.append(p)
assert len(seen) == 22
B = lambda x: "true" if x else "false"
print("def prefixes : List (List Bool) :=")
print("  [" + ",\n   ".join("[" + ", ".join(B(x) for x in p) + "]" for p in seen) + "]")
sizes = [sum(1 for g in ec.leaves if tuple(g[:6]) == p) for p in seen]
print("-- chunk sizes", sizes, sum(sizes))

reps = sorted(([c for c in range(21) if h[c]] for h in ec.reps.values()), key=lambda l: (len(l), l))
print("def repIdx : List (List Nat) :=")
print("  [" + ",\n   ".join("[" + ", ".join(map(str, l)) + "]" for l in reps) + "]")
