"""Gate 0 'known point' instance: TriangleEnc at a control's k with the link (TB, TC, S)
fixed to the control's values at one triangle; E (and AW at level 2) stay free.
Usage: fixlink.py <edges> <level> <tri index after shuffle> <seed> <out.cnf> [frac_E]
frac_E in [0,1]: also fix that fraction of the EB/EC variables (default 0)."""
import json, random, sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from encode import TriangleEnc
from plant import load, triangles, label, assignment, delta

path, level, ti, seed, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
frac = float(sys.argv[6]) if len(sys.argv) > 6 else 0.0
adj = load(path); k = len(adj[0])
enc = TriangleEnc(k, level).build()
tris = triangles(adj); random.Random(seed).shuffle(tris)
A, B, C = tris[ti]
lits = assignment(enc, adj, *label(adj, A, B, C))
keys = {vid: key for key, vid in enc.free_vars().items()}
rng = random.Random(seed + 1)
nfix = 0
for l in lits:
    t = keys[abs(l)][0]
    if t in ("TB", "TC", "S") or (t in ("EB", "EC") and rng.random() < frac):
        enc.cnf.append([l]); nfix += 1
enc.cnf.to_file(out)
meta = {"k": k, "level": level, "graph": path, "tri": (A, B, C), "delta": delta(adj, A, B, C), "fixed": nfix,
        "free": {"|".join(map(str, key)): vid for key, vid in enc.free_vars().items()}}
json.dump(meta, open(out + ".json", "w"))
print({x: meta[x] for x in ("k", "level", "tri", "delta", "fixed")}, len(enc.cnf.clauses))
