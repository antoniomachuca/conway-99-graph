#!/usr/bin/env python3
"""Stage 3 driver (2026-12-09): exact `#print axioms` capture + comparator (Lean kernel replay +
nanoda, both inside landrun) for the r00 closure modules.

Replaces `run_stage3_check.sh` for the actual run. Defects of that script, found before use:
  * its Phase A nanoda config had no `permitted_axioms` (nanoda hard-errors on any axiom when the
    list is empty) and no `nat_extension` (needed for `decide +kernel` proofs over Nat);
  * it omitted `ConwayLattice.HilbertReciprocityW15Corank2` and `Z2R00Hook.mate_eq_mt`;
  * it used one allowlist per module, so choice-free theorems in mixed modules
    (R00CVArith, GrandClassificationOrder11, R00GrandHook) were only checked against the
    classical list;
  * under `set -e` the first failing step aborted the run without a summary row.

This driver:
  1. runs `lake env lean <file>` on every target file and saves the full output; parses every
     `#print axioms` line into an exact axiom set; fails a module on any `sorryAx`, any axiom
     outside {propext, Classical.choice, Quot.sound}, or any `error:` line;
  2. groups the file's `#print axioms` declarations into choice-free (subset of
     [propext, Quot.sound]) and classical, and runs comparator once per non-empty group with
     the tight allowlist and `enable_nanoda: true` (comparator exports in landrun, checks
     statements and axioms, runs nanoda_bin in landrun, replays into the Lean kernel);
  3. writes summary.tsv, axioms.tsv and a sha256 manifest.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

STD = {"propext", "Classical.choice", "Quot.sound"}
CHOICE_FREE = ["propext", "Quot.sound"]
CLASSICAL = ["propext", "Classical.choice", "Quot.sound"]

# (pkg, module, file relative to its package dir)
TARGETS = [
    ("root", "Conway.R00CVQuotient", "Conway/R00CVQuotient.lean"),
    ("root", "Conway.R00CVReduce", "Conway/R00CVReduce.lean"),
    ("root", "Conway.Z2KNonEmptyHook", "Conway/Z2KNonEmptyHook.lean"),
    ("root", "Conway.Z2R00Hook", "Conway/Z2R00Hook.lean"),
    ("lattice", "ConwayLattice.R00CVArith", "ConwayLattice/R00CVArith.lean"),
    ("lattice", "ConwayLattice.R00CVCert", "ConwayLattice/R00CVCert.lean"),
    ("lattice", "ConwayLattice.R00CVQuadIndex", "ConwayLattice/R00CVQuadIndex.lean"),
    ("lattice", "ConwayLattice.R00CVSchurBridge", "ConwayLattice/R00CVSchurBridge.lean"),
    ("lattice", "ConwayLattice.HilbertReciprocityW15Corank2",
     "ConwayLattice/HilbertReciprocityW15Corank2.lean"),
    ("lattice", "ConwayLattice.GrandClassificationOrder11",
     "ConwayLattice/GrandClassificationOrder11.lean"),
    ("lattice", "ConwayLattice.R00GrandHook", "ConwayLattice/R00GrandHook.lean"),
]

RE_PRINT = re.compile(r"^#print axioms\s+(\S+)", re.M)
RE_DEP = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
RE_NODEP = re.compile(r"'([^']+)' does not depend on any axioms")


def sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run(cmd, cwd, log: Path, env) -> tuple[int, float]:
    t0 = time.time()
    with log.open("w") as fh:
        rc = subprocess.call(cmd, cwd=cwd, stdout=fh, stderr=subprocess.STDOUT, env=env)
    return rc, time.time() - t0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--tools", required=True)
    ap.add_argument("--only", default=None, help="comma-separated module names")
    ap.add_argument("--skip-comparator", action="store_true")
    args = ap.parse_args()

    repo = Path(args.repo).resolve()
    out = Path(args.out).resolve()
    tools = Path(args.tools).resolve()
    (out / "logs").mkdir(parents=True, exist_ok=True)
    (out / "configs").mkdir(parents=True, exist_ok=True)

    env = dict(os.environ)
    home = Path.home()
    env["PATH"] = f"{home}/.elan/bin:{env.get('PATH', '')}"
    env["COMPARATOR_LEAN4EXPORT"] = str(tools / "lean4export/.lake/build/bin/lean4export")
    env["COMPARATOR_NANODA"] = str(tools / "nanoda_lib/target/release/nanoda_bin")
    env["COMPARATOR_LANDRUN"] = str(tools / "bin/landrun")
    comparator = tools / "comparator/.lake/build/bin/comparator"
    for k in ("COMPARATOR_LEAN4EXPORT", "COMPARATOR_NANODA", "COMPARATOR_LANDRUN"):
        if not os.access(env[k], os.X_OK):
            print(f"MISSING {env[k]}")
            return 2
    if not os.access(comparator, os.X_OK):
        print(f"MISSING {comparator}")
        return 2

    only = set(args.only.split(",")) if args.only else None
    summary = out / "summary.tsv"
    axtsv = out / "axioms.tsv"
    new = not summary.exists()
    sf = summary.open("a")
    af = axtsv.open("a")
    if new:
        sf.write("module\tstep\tgroup\tn_decls\trc\twall_s\tlog\n")
        af.write("module\tdecl\taxioms\tclass\n")
    overall = 0

    for pkg, mod, rel in TARGETS:
        if only and mod not in only:
            continue
        wd = repo if pkg == "root" else repo / "ConwayLattice"
        src = wd / rel
        tag = mod.replace(".", "_")
        names = RE_PRINT.findall(src.read_text())

        # 1. exact #print axioms via lake env lean
        lg = out / "logs" / f"{tag}_lean.log"
        rc, wall = run(["lake", "env", "lean", rel], wd, lg, env)
        txt = lg.read_text(errors="replace")
        problems = []
        if rc != 0:
            problems.append(f"lean rc={rc}")
        if re.search(r"(^|\n)[^\n]*error:", txt):
            problems.append("error: line in output")
        got: dict[str, list[str]] = {}
        for m in RE_DEP.finditer(txt):
            got[m.group(1)] = [a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()]
        for m in RE_NODEP.finditer(txt):
            got[m.group(1)] = []
        groups = {"choice-free": [], "classical": []}
        for n in names:
            if n not in got:
                problems.append(f"no #print axioms output for {n}")
                continue
            axs = got[n]
            bad = [a for a in axs if a not in STD]
            if bad:
                problems.append(f"{n}: non-standard axioms {bad}")
            cls = "classical" if "Classical.choice" in axs else "choice-free"
            groups[cls].append(n)
            af.write(f"{mod}\t{n}\t[{', '.join(axs)}]\t{cls}\n")
        af.flush()
        status = 0 if not problems else 1
        sf.write(f"{mod}\tprint_axioms\tall\t{len(names)}\t{status if status else rc}\t{wall:.1f}\t{lg.name}\n")
        sf.flush()
        print(f"[{mod}] print_axioms decls={len(names)} rc={rc} wall={wall:.1f}s problems={problems}")
        if problems:
            overall = 1
            (out / "logs" / f"{tag}_PROBLEMS.txt").write_text("\n".join(problems) + "\n")
            continue
        if args.skip_comparator:
            continue

        # 2. comparator per axiom group (tight allowlist)
        for cls, decls in groups.items():
            if not decls:
                continue
            cfg = {
                "challenge_module": mod,
                "solution_module": mod,
                "theorem_names": decls,
                "permitted_axioms": CHOICE_FREE if cls == "choice-free" else CLASSICAL,
                "enable_nanoda": True,
            }
            cp = out / "configs" / f"{tag}_{cls}.json"
            cp.write_text(json.dumps(cfg, indent=2) + "\n")
            clog = out / "logs" / f"{tag}_{cls}_comparator.log"
            rc, wall = run(["lake", "env", str(comparator), str(cp)], wd, clog, env)
            ctxt = clog.read_text(errors="replace")
            ok = (rc == 0 and "Your solution is okay!" in ctxt
                  and "Nanoda kernel accepts the solution" in ctxt
                  and "Lean default kernel accepts the solution" in ctxt)
            sf.write(f"{mod}\tcomparator\t{cls}\t{len(decls)}\t{0 if ok else (rc or 1)}\t{wall:.1f}\t{clog.name}\n")
            sf.flush()
            print(f"[{mod}] comparator {cls} decls={len(decls)} rc={rc} ok={ok} wall={wall:.1f}s")
            if not ok:
                overall = 1

    sf.close()
    af.close()
    files = sorted(p for p in out.rglob("*") if p.is_file() and p.name != "sha256_manifest.txt")
    (out / "sha256_manifest.txt").write_text(
        "".join(f"{sha256(p)}  {p.relative_to(out).as_posix()}\n" for p in files))
    print("STAGE3_STATUS", "PASS" if overall == 0 else "FAIL")
    return overall


if __name__ == "__main__":
    sys.exit(main())
