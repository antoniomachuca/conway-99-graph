#!/usr/bin/env python3
"""Resume run_r07_proved.py from disk (2026-11-20).
Leaves with a drat file and a drat-trim log ending in `s VERIFIED` (rc not recorded; the
original script deleted the cnf only after rc==0 + s VERIFIED) are reused.  Leaves of
depth 1/2 without such a log failed in the original run and are reported as failed, so the
tree expands exactly as before.  Depth-3 leaves without a verified log are solved again:
CaDiCaL -t 3600, then Kissat --time=7200, drat-trim -t 30000."""
import hashlib, os, subprocess, time
import run_r07_proved as R

W = R.WORK_DIR

def verified_on_disk(lid):
    tl, dp = f"{W}/logs/{lid}.trim.log", f"{W}/drat/{lid}.drat"
    if not (os.path.exists(tl) and os.path.exists(dp)):
        return False
    txt = open(tl).read().replace("\r", "\n")
    return any(l.strip() == "s VERIFIED" for l in txt.splitlines())

def solve_long(lid, lits, base):
    os.makedirs(f"{W}/cubes", exist_ok=True)
    cnf, drat = f"{W}/cubes/{lid}.cnf", f"{W}/drat/{lid}.drat"
    slog, tlog = f"{W}/logs/{lid}.long.solve.log", f"{W}/logs/{lid}.trim.log"
    with open(cnf, "w") as f:
        f.write(f"p cnf 963144 {len(base) + len(lits)}\n")
        f.writelines(base)
        for l in lits:
            f.write(f"{l} 0\n")
    for solver, cmd in (("cadical", ["nice", "-n", "10", R.CAD2, "-t", "3600", cnf, drat]),
                        ("kissat", ["nice", "-n", "10", R.KISS, "--time=7200", cnf, drat])):
        t0 = time.time()
        subprocess.run(cmd, stdout=open(slog, "w"), stderr=subprocess.STDOUT)
        sw = time.time() - t0
        if "s UNSATISFIABLE" not in open(slog).read():
            continue
        t1 = time.time()
        rt = subprocess.run(["nice", "-n", "10", R.DRAT, cnf, drat, "-t", "30000"],
                            stdout=open(tlog, "w"), stderr=subprocess.STDOUT)
        tw = time.time() - t1
        txt = open(tlog).read().replace("\r", "\n")
        if rt.returncode == 0 and any(l.strip() == "s VERIFIED" for l in txt.splitlines()):
            os.remove(cnf)
            return {"leaf_id": lid, "ok": True, "solver": solver, "solve_s": round(sw, 3),
                    "trim_s": round(tw, 3), "drat_bytes": os.path.getsize(drat),
                    "drat_sha256": hashlib.sha256(open(drat, "rb").read()).hexdigest()}
    for p in (cnf, drat):
        if os.path.exists(p):
            os.remove(p)
    return {"leaf_id": lid, "ok": False, "solver": "cadical+kissat", "rc": -1}

def cached(lid, lits, base, timeout_s=30, solver="cadical"):
    if verified_on_disk(lid):
        dp = f"{W}/drat/{lid}.drat"
        sl = open(f"{W}/logs/{lid}.solve.log", errors="replace").read() if os.path.exists(f"{W}/logs/{lid}.solve.log") else ""
        return {"leaf_id": lid, "ok": True, "solver": "kissat" if "kissat" in sl[:2000].lower() else "cadical",
                "solve_s": -1, "trim_s": -1, "drat_bytes": os.path.getsize(dp),
                "drat_sha256": hashlib.sha256(open(dp, "rb").read()).hexdigest()}
    if "_d3_" in lid:
        print(f"[finish] long solve {lid}", flush=True)
        r = solve_long(lid, lits, base)
        print(f"[finish] {lid} ok={r['ok']} solver={r['solver']}", flush=True)
        return r
    return {"leaf_id": lid, "ok": False, "solver": solver, "rc": 0, "solve_s": 0}

R.run_solve_and_verify = cached
R.main()
