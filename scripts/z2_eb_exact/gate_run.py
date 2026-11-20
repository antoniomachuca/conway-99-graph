"""Gate 0 / class runner (prompt 44 §5.3).  EXPLORED tool.

  python3 -I -B gate_run.py m1 ID OPB CNF TIME drat|nodrat OUTDIR
  python3 -I -B gate_run.py m2 ID OPB - TIME - OUTDIR

m1: nice -n 10 kissat --time=TIME CNF [PROOF].  On UNSAT with drat: drat-trim -t 20000 -c CORE.
    The s line is read with the CR removed; VERIFIED needs 's VERIFIED' and exit code 0.
    Proof rules of scratch/hz2_p44/shared_rules.md: deleted after SAT/TIMEOUT/UNKNOWN, and after
    VERIFIED rc 0 once the core is written (sha256 and size recorded first), or NOT VERIFIED rc 1.
m2: cpsat_run.py with num_workers 6, seed 1, TIME.
On SAT the assignment goes through rowcheck.  One JSON line is appended to OUTDIR/results.jsonl.
"""
import hashlib
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from opb_cnf import read_opb  # noqa: E402
from rowcheck import read_point, violated  # noqa: E402

KISSAT = "/opt/homebrew/bin/kissat"
DRAT = os.path.expanduser("~/conway_scratch/tools/drat-trim/drat-trim")
PROOFS = "/Volumes/Untitled/conway_eb_exact_p44"
VENV = os.path.expanduser("~/conway_scratch/venv_cpsat/bin/python")


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while chunk := fh.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def m1(rid, opb, cnf, tlim, drat, out):
    log = os.path.join(out, f"{rid}.m1.log")
    proof = os.path.join(PROOFS, f"{rid}.drat") if drat else None
    cmd = ["nice", "-n", "10", KISSAT, f"--time={tlim}", cnf] + ([proof] if proof else [])
    t0 = time.time()
    with open(log, "w") as fh:
        rc = subprocess.run(cmd, stdout=fh, stderr=subprocess.STDOUT).returncode
    enc = "orbit-value" if os.path.basename(cnf).startswith("ov_") else "flat"
    res = {"id": rid, "method": f"M1 kissat 4.0.4 {enc}", "opb": opb, "cnf": cnf,
           "cnf_sha256": sha(cnf), "time_limit": tlim, "drat": drat, "kissat_rc": rc,
           "seconds": round(time.time() - t0, 1), "log": log,
           "verdict": {10: "SAT", 20: "UNSAT"}.get(rc, "TIMEOUT/UNKNOWN")}
    for ln in open(log):
        if ln.startswith("c conflicts:"):
            res["conflicts"] = int(ln.split()[2])
    if rc == 10:
        nv, rows = read_opb(opb)
        res["rowcheck_violated"] = len(violated(rows, read_point(log, nv)))
    if proof and os.path.exists(proof):
        res["proof_bytes"] = os.path.getsize(proof)
        if rc == 20:
            res["proof_sha256"] = sha(proof)
            core = os.path.join(out, f"{rid}.core")
            dlog = os.path.join(out, f"{rid}.drat_trim.log")
            t1 = time.time()
            with open(dlog, "w") as fh:
                drc = subprocess.run(["nice", "-n", "10", DRAT, cnf, proof, "-t", "20000",
                                      "-c", core], stdout=fh, stderr=subprocess.STDOUT).returncode
            sline = next((ln.replace("\r", "").strip() for ln in open(dlog)
                          if ln.replace("\r", "").startswith("s ")), None)
            res.update({"drat_trim_s": sline, "drat_trim_rc": drc, "drat_trim_log": dlog,
                        "drat_trim_seconds": round(time.time() - t1, 1)})
            for ln in open(dlog):
                if "clauses in core" in ln:
                    res["core_clauses"] = int(ln.split()[1])
            if (sline == "s VERIFIED" and drc == 0 and os.path.exists(core)) or \
               (sline == "s NOT VERIFIED" and drc == 1):
                os.remove(proof)
                res["proof_deleted"] = True
            else:
                res["proof_kept"] = proof
        else:
            os.remove(proof)
            res["proof_deleted"] = True
    return res


def m2(rid, opb, tlim, out):
    prefix = os.path.join(out, f"{rid}.m2")
    t0 = time.time()
    p = subprocess.run(["nice", "-n", "10", VENV, "-I", "-B", os.path.join(HERE, "cpsat_run.py"),
                        opb, prefix, str(tlim), "6", "1"], capture_output=True, text=True)
    with open(prefix + ".log", "w") as fh:
        fh.write(p.stdout + p.stderr)
    res = {"id": rid, "method": "M2 cp-sat 6 workers seed 1", "opb": opb, "time_limit": tlim,
           "rc": p.returncode, "seconds": round(time.time() - t0, 1), "log": prefix + ".log"}
    if os.path.exists(prefix + ".json"):
        r = json.load(open(prefix + ".json"))
        res.update({k: r[k] for k in ("status", "wall_time", "conflicts", "ortools")})
        if "rowcheck_violated" in r:
            nv, rows = read_opb(opb)
            res["rowcheck_violated"] = len(violated(rows, read_point(r["point"], nv)))
        res["verdict"] = {"INFEASIBLE": "UNSAT", "OPTIMAL": "SAT", "FEASIBLE": "SAT"}.get(
            r["status"], "TIMEOUT/UNKNOWN")
    return res


def main():
    meth, rid, opb, cnf, tlim, drat, out = sys.argv[1:8]
    os.makedirs(out, exist_ok=True)
    res = m1(rid, opb, cnf, int(tlim), drat == "drat", out) if meth == "m1" else \
        m2(rid, opb, int(tlim), out)
    res["finished"] = time.strftime("%Y-%m-%d %H:%M:%S")
    with open(os.path.join(out, "results.jsonl"), "a") as fh:
        fh.write(json.dumps(res) + "\n")
    print(json.dumps(res))


if __name__ == "__main__":
    main()
