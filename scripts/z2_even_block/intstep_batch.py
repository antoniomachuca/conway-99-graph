"""Run intstep.py jobs one at a time, within the limits of prompt 31b.  EXPLORED tool.

  caffeinate -i python3 -I intstep_batch.py JOBS.txt OUTDIR

JOBS.txt has one job per line: NAME followed by the intstep.py arguments without the OUT file,
e.g. "c017 class CLASSES.json 17 0 1800".  Each job runs as `nice -n 10 python3 -I intstep.py
ARGS OUTDIR/NAME.json` in its own process group, is killed at the MILP limit plus CAP_EXTRA
seconds or above 8 GiB resident (whole process group), and appends one JSON line to
OUTDIR/status.log.  Jobs whose NAME.json exists are skipped, so the batch can be restarted.
A file OUTDIR/stop stops the batch before the next job.
"""
import json
import os
import signal
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
CAP_KB = 8 * 1024 * 1024
CAP_EXTRA = float(os.environ.get("CAP_EXTRA", "1500"))


def group_rss_kb(pgid):
    out = subprocess.run(["ps", "-ax", "-o", "pgid=,rss="], capture_output=True, text=True).stdout
    tot = 0
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 2 and int(parts[0]) == pgid:
            tot += int(parts[1])
    return tot


def run_job(name, args, outdir, tlim):
    out = os.path.join(outdir, name + ".json")
    log = os.path.join(outdir, name + ".log")
    cap = tlim + CAP_EXTRA
    t0 = time.time()
    peak = 0
    killed = None
    with open(log, "w") as fh:
        p = subprocess.Popen(["/usr/bin/nice", "-n", "10", sys.executable, "-I",
                              os.path.join(HERE, "intstep.py")] + args + [out],
                             stdout=fh, stderr=subprocess.STDOUT, start_new_session=True)
        while p.poll() is None:
            time.sleep(2.0)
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
    rec = {"job": name, "args": args, "rc": p.returncode, "wall_s": round(time.time() - t0, 1),
           "peak_rss_mb": peak // 1024, "killed": killed}
    if os.path.exists(out):
        r = json.load(open(out))
        rec["verdict"] = r.get("verdict")
        rec["milp"] = r.get("milp")
        if "aw" in r:
            rec["aw"] = r["aw"].get("verdict")
    with open(os.path.join(outdir, "status.log"), "a") as fh:
        fh.write(json.dumps(rec) + "\n")
    print(json.dumps(rec), flush=True)


def main():
    jobs, outdir = sys.argv[1], sys.argv[2]
    os.makedirs(outdir, exist_ok=True)
    for line in open(jobs):
        parts = line.split()
        if not parts or parts[0].startswith("#"):
            continue
        if os.path.exists(os.path.join(outdir, "stop")):
            print("stop file found", flush=True)
            break
        name, args = parts[0], parts[1:]
        if os.path.exists(os.path.join(outdir, name + ".json")):
            continue
        tlim = float(args[4] if args[0] == "class" else args[3])
        run_job(name, args, outdir, tlim)


if __name__ == "__main__":
    main()
