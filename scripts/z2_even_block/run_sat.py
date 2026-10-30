"""Kissat + drat-trim on one local CNF, within the limits of prompt 31 §2.  EXPLORED tool.

  python3 -I run_sat.py CNF [SECONDS [KISSAT_OPTION ...]]

Runs Kissat 4.0.4 at nice 10 with a binary DRAT proof, kills the process group at SECONDS
(at most 1200) or above 8 GiB resident, and appends one JSON line to status.log next to the
CNF.  On UNSAT runs drat-trim (nice 10, same cap) with -c CORE.  A verdict counts as VERIFIED
only if the drat-trim result line (carriage returns removed) is "s VERIFIED" and its exit code
is 0.  The DRAT file is deleted after SAT, UNKNOWN or a kill; after a VERIFIED check it is
compressed to CNF.drat.zst; otherwise it is kept as is.  On SAT the model goes to CNF.model.
"""
import hashlib
import json
import os
import signal
import subprocess
import sys
import time

KISSAT = "/opt/homebrew/bin/kissat"
DRAT_TRIM = os.path.expanduser("~/conway_scratch/tools/drat-trim/drat-trim")
CAP_S = 1200
CAP_KB = 8 * 1024 * 1024


def group_rss_kb(pgid):
    out = subprocess.run(["ps", "-ax", "-o", "pgid=,rss="], capture_output=True, text=True).stdout
    return sum(int(r) for g, r in (l.split() for l in out.splitlines() if l.strip())
               if int(g) == pgid)


def bounded(cmd, log, cap):
    t0 = time.time()
    peak = 0
    with open(log, "w") as fh:
        p = subprocess.Popen(["/usr/bin/nice", "-n", "10"] + cmd, stdout=fh,
                             stderr=subprocess.STDOUT, start_new_session=True)
        killed = None
        while p.poll() is None:
            time.sleep(1.0)
            rss = group_rss_kb(p.pid)
            peak = max(peak, rss)
            if time.time() - t0 > cap:
                killed = "time"
            elif rss > CAP_KB:
                killed = "memory"
            if killed:
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                p.wait()
                break
    return p.returncode, time.time() - t0, peak, killed


def result_line(log):
    with open(log, errors="replace") as fh:
        for line in fh.read().replace("\r", "\n").splitlines():
            if line.startswith("s "):
                return line.strip()
    return None


def main():
    cnf = os.path.abspath(sys.argv[1])
    cap = min(float(sys.argv[2]) if len(sys.argv) > 2 else CAP_S, CAP_S)
    opts = sys.argv[3:]
    stem = cnf[:-4]
    proof = stem + ".drat"
    with open(cnf, "rb") as fh:
        sha = hashlib.sha256(fh.read()).hexdigest()
    rc, wall, peak, killed = bounded([KISSAT, "-q", f"--time={int(cap)}"] + opts + [cnf, proof],
                                     stem + ".kissat.log", cap + 30)
    verdict = result_line(stem + ".kissat.log") if not killed else None
    rec = {"cnf": os.path.basename(cnf), "sha256": sha, "solver": "kissat 4.0.4", "rc": rc,
           "verdict": verdict, "wall_s": round(wall, 1), "peak_rss_mb": peak // 1024,
           "killed": killed, "kissat_opts": opts}
    if verdict == "s SATISFIABLE":
        with open(stem + ".kissat.log") as fh, open(stem + ".model", "w") as out:
            out.write("".join(l for l in fh if l.startswith("v ")))
    if verdict == "s UNSATISFIABLE":
        rec["drat_bytes"] = os.path.getsize(proof)
        core = stem + ".core.cnf"
        drc, dwall, dpeak, dkilled = bounded([DRAT_TRIM, cnf, proof, "-c", core, "-t", str(int(cap))],
                                             stem + ".drat.log", cap + 30)
        dres = result_line(stem + ".drat.log")
        rec.update({"drat_rc": drc, "drat_result": dres, "drat_wall_s": round(dwall, 1),
                    "drat_killed": dkilled})
        rec["verified"] = dres == "s VERIFIED" and drc == 0 and not dkilled
        if rec["verified"] and os.path.exists(core):
            with open(core) as fh:
                rec["core_clauses"] = sum(1 for l in fh if l and l[0] not in "cp")
            z = subprocess.run(["/opt/homebrew/bin/zstd", "-q", "-19", "--rm", proof])
            rec["drat_zst"] = z.returncode == 0
    elif os.path.exists(proof):
        os.remove(proof)
        rec["drat_deleted"] = True
    with open(os.path.join(os.path.dirname(cnf), "status.log"), "a") as fh:
        fh.write(json.dumps(rec) + "\n")
    print(json.dumps(rec))


if __name__ == "__main__":
    main()
