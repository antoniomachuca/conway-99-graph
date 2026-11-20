#!/usr/bin/env python3
"""Audit a K-type certificate on omarchy (2026-11-20).

usage: audit_cert.py <r> <lean_cubes.txt> [--sha]

Checks: the cubes written by `lake env lean --run Z2R0<r>CertTxt.lean` are distinct and equal,
as a set, the cubes of the 'drat' reps in r0<r>.json; for each, the solve log ends in
`s UNSATISFIABLE`, the trim log has a line `s VERIFIED` and no `s NOT VERIFIED`, the DRAT file
is non-empty, and (with --sha) its sha256 equals the one recorded at solve time.
"""
import hashlib, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
r = int(sys.argv[1])
lean = [tuple(int(x) for x in l.split()) for l in open(sys.argv[2]) if l.strip() or l == "\n"]
sha = "--sha" in sys.argv
st = json.load(open(os.path.join(HERE, f"r{r:02d}.json")))
W = os.path.join(HERE, f"r{r:02d}")
drat = {tuple(x["cube"]): x for x in st["reps"] if x["status"] == "drat"}
bad = 0
if len(set(lean)) != len(lean):
    print("duplicate Lean cubes"); bad += 1
if set(lean) != set(drat):
    print("set mismatch: lean-only", len(set(lean) - set(drat)), "solved-only", len(set(drat) - set(lean)))
    bad += 1
for c in lean:
    x = drat.get(c)
    if x is None:
        continue
    lid = f"r{r:02d}_{x['id']}"
    s = open(f"{W}/logs/{lid}.solve.log").read()
    t = open(f"{W}/logs/{lid}.trim.log").read().replace("\r", "\n").splitlines()
    d = f"{W}/drat/{lid}.drat"
    ok = ("s UNSATISFIABLE" in s and any(l.strip() == "s VERIFIED" for l in t)
          and not any("s NOT VERIFIED" in l for l in t) and os.path.getsize(d) > 0)
    if ok and sha:
        h = hashlib.sha256()
        with open(d, "rb") as f:
            for b in iter(lambda: f.read(1 << 24), b""):
                h.update(b)
        ok = h.hexdigest() == x["solve"]["drat_sha256"]
    if not ok:
        print("BAD", lid); bad += 1
print(f"r{r:02d}: lean cubes {len(lean)}, drat reps {len(drat)}, bad {bad}")
