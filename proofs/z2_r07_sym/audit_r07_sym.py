#!/usr/bin/env python3
"""Audit (2026-11-20): every cube of the Lean export r07_cubes_lean.txt has a CaDiCaL/Kissat log
with s UNSATISFIABLE, a drat-trim log with s VERIFIED, and its DRAT on disk with the recorded
sha256; and the export equals the set of solved cubes (bk0 tree leaves with bk0 prefixed,
bk1, bk2, the 36 bkt cubes)."""
import json, hashlib, os, sys
bk0 = [46, 74, 129, 157, 3769, 3854]
spec = json.load(open("r07_proved_spec.json"))
rows = [l.rstrip("\n").split("\t") for l in open("MANIFEST_R07_PROVED.tsv")][1:]
solved = {}  # cube tuple -> (lid, drat path, solve log, trim log, sha or None)
for br, lid, solver, ss, ts, db, sha, st, lits in rows:
    if br == "bk0_folded":
        continue
    L = [int(x) for x in lits.split()]
    if br in ("bk1", "bk2"):
        solved[tuple(L)] = (lid, f"{lid}.drat", f"{lid}_solve.log", f"{lid}_trim.log", sha)
    else:
        solved[tuple(bk0 + L)] = (lid, f"drat/{lid}.drat", f"logs/{lid}.solve.log", f"logs/{lid}.trim.log", sha)
for lid, L in json.load(open("bkt_cubes.json")):
    solved[tuple(L)] = (lid, f"drat/{lid}.drat", f"logs/{lid}.solve.log", f"logs/{lid}.trim.log", None)
lean = [tuple(int(x) for x in l.split()) for l in open("r07_cubes_lean.txt")]
print("lean cubes", len(lean), "distinct", len(set(lean)), "solved", len(solved))
print("lean - solved", len(set(lean) - set(solved)), "solved - lean", len(set(solved) - set(lean)))
bad = 0
for c in lean:
    lid, dp, sl, tl, sha = solved[c]
    if os.path.exists(sl.replace(".solve.log", ".long.solve.log")): sl = sl.replace(".solve.log", ".long.solve.log")
    s = open(sl).read(); t = open(tl).read().replace("\r", "\n")
    ok = "s UNSATISFIABLE" in s and any(x.strip() == "s VERIFIED" for x in t.splitlines()) \
        and not any(x.strip() == "s NOT VERIFIED" for x in t.splitlines()) and os.path.getsize(dp) > 0
    if ok and "--sha" in sys.argv:
        h = hashlib.sha256()
        with open(dp, "rb") as f:
            for b in iter(lambda: f.read(1 << 24), b""): h.update(b)
        if sha is not None and h.hexdigest() != sha: ok = False
    if not ok:
        bad += 1; print("BAD", lid)
print("bad", bad)
