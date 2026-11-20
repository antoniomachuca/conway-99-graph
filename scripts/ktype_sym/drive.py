#!/usr/bin/env python3
"""Breadth-first triage driver for one K-type (omarchy, 2026-11-20).

Level by level: every 'new' rep of the current level is solved (CaDiCaL -t T, DRAT, drat-trim)
on base = Z2K_base + cut_tail_v2 + Z2K2_rNN_units plus the rep's units.  A verified rep becomes
'drat'; otherwise 'hard' and it is split on the next group (ktsym.expand).  State in rNN.json,
one result line per solve in res_rNN.jsonl (re-imported on restart).

usage: drive.py <r> <workers> <timeout_s>
"""
import concurrent.futures, json, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, "/home/antoniomachuca/conway_kit/r07_proved_20261120")
import ktsym as K  # noqa
import run_r07_proved as R  # noqa

r, workers, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
R.WORK_DIR = os.path.join(HERE, f"r{r:02d}")
os.makedirs(R.WORK_DIR, exist_ok=True)
base = []
for f in ("Z2K_base.cnf", "cut_tail_v2.cnf", f"Z2K2_r{r:02d}_units.cnf"):
    base += open(os.path.join(HERE, f)).readlines()
resf = os.path.join(HERE, f"res_r{r:02d}.jsonl")


def log(msg):
    print(time.strftime("%H:%M:%S"), msg, flush=True)


def apply(st, res):
    idx = {f"r{r:02d}_{x['id']}": x for x in st["reps"]}
    for d in res:
        x = idx.get(d["leaf_id"])
        if x is None or x["status"] != "new":
            continue
        if d["ok"]:
            x["status"] = "drat"
            x["solve"] = {k: d[k] for k in ("solver", "solve_s", "trim_s", "drat_bytes", "drat_sha256")}
        else:
            x["status"] = "hard"


st = K.load(r)
if os.path.exists(resf):
    apply(st, [json.loads(l) for l in open(resf) if l.strip()])
    K.save(r, st)

while True:
    new = [x for x in st["reps"] if x["status"] == "new"]
    hard_levels = sorted({x["level"] for x in st["reps"] if x["status"] == "hard"})
    if not new and not hard_levels:
        log(f"[DONE] r{r:02d}: every rep killed")
        break
    if new:
        level = min(x["level"] for x in new)
        if hard_levels and hard_levels[0] < level:
            level = None
    else:
        level = None
    if level is None:
        lv = hard_levels[0]
        if lv + 1 >= len(st["groups"]):
            log(f"[STOP] r{r:02d}: hard reps at last group level {lv}")
            break
        n, m = K.expand(st, lv)
        K.save(r, st)
        log(f"expand level {lv}: {n} hard reps -> level {lv + 1} has {m} reps")
        continue
    jobs = [x for x in new if x["level"] == level]
    if level > 0 and st["groups"][level - 1][0] == "bin":
        blind = [x for x in jobs if x["cube"] and x["cube"][-1] < 0]
        for x in blind:
            x["status"] = "hard"
        jobs = [x for x in jobs if x["status"] == "new"]
        if blind:
            K.save(r, st)
            log(f"level {level}: {len(blind)} bin-negative reps expanded without triage")
        if not jobs:
            continue
    log(f"triage level {level}: {len(jobs)} reps, T={T}")
    ok = bad = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(R.run_solve_and_verify, f"r{r:02d}_{x['id']}", x["cube"], base, T, "cadical")
                for x in jobs]
        with open(resf, "a") as rf:
            for fu in concurrent.futures.as_completed(futs):
                d = fu.result()
                rf.write(json.dumps(d) + "\n"); rf.flush()
                apply(st, [d])
                ok += d["ok"]; bad += not d["ok"]
    K.save(r, st)
    log(f"level {level}: drat {ok}, hard {bad}")
