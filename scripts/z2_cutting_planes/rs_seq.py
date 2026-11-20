"""RoundingSat on Gamma3, then the six target classes, one job at a time.  EXPLORED.

No proof log on the long runs.  The k3 attempt wrote about 440 MB in two minutes
with no verdict.  Class 12 is the exception: its LP is one negative row, so the
proof is expected to be short.

Exits 2 if Gamma3 or an untwisted class is reported unsatisfiable, before the
remaining jobs, so that result can be checked before anything else is started.
"""
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
RS = os.path.expanduser("~/conway_scratch/tools/roundingsat/build/roundingsat")
D = os.path.join(lib.OUT, "rs")
PY = sys.executable
UNTWISTED = [0, 181, 245, 153, 141]


def _status(log):
    s = None
    conflicts = None
    for line in open(log, errors="replace"):
        if line.startswith("s "):
            s = line.strip()
        if line.startswith("c conflicts "):
            parts = line.split()
            if len(parts) >= 3 and parts[2].isdigit():
                conflicts = int(parts[2])
    return s, conflicts


def _run(name, opb, tlim, proof=None):
    log = os.path.join(D, name + ".log")
    cmd = [RS, f"--time-limit={tlim}", "--verbosity=1", "--print-sol=1"]
    if proof:
        cmd.append(f"--proof-log={proof}")
    cmd.append(opb)
    # The solver limit is CPU time.  The wrapper is wall time, with slack so a
    # busy core still reaches the solver limit and prints s TIMELIMIT.
    wrap = [PY, "-I", os.path.join(HERE, "bounded.py"), str(int(tlim * 1.4) + 60), log, "--"] + cmd
    print(f"=== {name} tlim {tlim} ===", flush=True)
    rc = subprocess.call(wrap)
    s, conflicts = _status(log)
    print(json_line(name, s, conflicts, rc), flush=True)
    return s, conflicts, rc


def json_line(name, s, conflicts, rc):
    import json
    return json.dumps({"job": name, "s": s, "conflicts": conflicts, "rc": rc})


def _export(args):
    rc = subprocess.call([PY, "-I", os.path.join(HERE, "export_opb.py")] + args)
    if rc != 0:
        raise SystemExit(f"export failed: {args}")


def _gamma_point(log, point):
    line = None
    for raw in open(log, errors="replace"):
        if raw.startswith("v "):
            line = raw
    if line is None:
        print(json_line("gamma_point", "no solution line", None, 0), flush=True)
        return
    want = [int(v) for v in open(point)]
    got = {}
    for tok in line.split()[1:]:
        neg = tok[0] == "-"
        col = int(tok.lstrip("-")[1:]) - 1
        got[col] = 0 if neg else 1
    if len(got) != len(want):
        print(json_line("gamma_point", f"length {len(got)} vs {len(want)}", None, 1), flush=True)
        return
    diff = sum(1 for i, v in enumerate(want) if got.get(i) != v)
    print(json_line("gamma_point", f"differing entries {diff}", None, 0 if diff == 0 else 1), flush=True)


def main():
    os.makedirs(D, exist_ok=True)
    if not os.path.isfile(RS):
        raise SystemExit("roundingsat binary missing")
    _export(["gamma", os.path.join(D, "gamma.opb")])
    s, _c, _rc = _run("gamma", os.path.join(D, "gamma.opb"), 1800)
    if s and "UNSATISFIABLE" in s:
        print("STOP gamma reported unsatisfiable", flush=True)
        return 2
    if s and "SATISFIABLE" in s:
        _gamma_point(os.path.join(D, "gamma.log"), os.path.join(D, "gamma.opb.point"))
    for idx in UNTWISTED:
        opb = os.path.join(D, f"c{idx:03d}.opb")
        _export(["class", str(idx), opb])
        s, _c, _rc = _run(f"c{idx:03d}", opb, 1800)
        if s and "UNSATISFIABLE" in s:
            print(f"STOP class {idx} reported unsatisfiable", flush=True)
            return 2
    opb = os.path.join(D, "c012.opb")
    proof = os.path.join(D, "c012.veripb")
    _export(["class", "12", opb])
    s, _c, _rc = _run("c012", opb, 180, proof=proof)
    if s and "UNSATISFIABLE" in s and os.path.isfile(proof):
        if os.path.getsize(proof) > 500_000_000:
            print("class 12 proof over 500 MB, not checked", flush=True)
        else:
            ver = os.path.expanduser("~/conway_scratch/venv_cp/bin/veripb")
            vlog = os.path.join(D, "c012_veripb.log")
            with open(vlog, "w") as fh:
                rc = subprocess.call([ver, opb, proof], stdout=fh, stderr=subprocess.STDOUT)
            print(json_line("c012_veripb", open(vlog).read()[-400:].replace("\n", " | "), None, rc), flush=True)
    print("ALL_RS_DONE", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
