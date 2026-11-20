"""Print tcTab (21 x 21, row t = transposition (e1 t, e2 t)) and repTab (29 Bool rows). No solver."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import estimate_canon as ec
rows = [[ec.tc(ec.E1[t], ec.E2[t], c) for c in range(21)] for t in range(21)]
print("def tcTab : List (List Nat) :=")
print("  [" + ",\n   ".join("[" + ", ".join(map(str, r)) + "]" for r in rows) + "]")
reps = sorted(([c for c in range(21) if h[c]] for h in ec.reps.values()), key=lambda l: (len(l), l))
B = lambda x: "true" if x else "false"
print("def repTab : List (List Bool) :=")
print("  [" + ",\n   ".join("[" + ", ".join(B(c in l) for c in range(21)) + "]" for l in reps) + "]")
