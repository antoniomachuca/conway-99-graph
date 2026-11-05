#!/usr/bin/env python3
"""Equivalence test between H1's CNF encoder (decided by Kissat) and independent checker.

Spec: h3_audit (H3, auditor)
"""
import argparse
import hashlib
import json
import os
import random
import subprocess
import sys
import time
from collections import Counter
from typing import Any, Dict, List, Optional, Tuple

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "../..")))

from scripts.z2_c3b.check_pages import check, compute_N, compute_R, get_W

FROM_TERM = "term_8db92fc0-a85d-49c0-a538-3f107d8eac9a"
TASK_ID = "task_5ed3cc49c661"
DISPATCH_ID = "ctx_8e9b1078ae58"


def send_heartbeat():
    cmd = [
        "orca", "orchestration", "send",
        "--from", FROM_TERM,
        "--type", "heartbeat",
        "--subject", "alive",
        "--task-id", TASK_ID,
        "--dispatch-id", DISPATCH_ID,
        "--phase", "investigating"
    ]
    subprocess.run(cmd, capture_output=True, text=True)


def check_inbox():
    cmd = [
        "orca", "orchestration", "check",
        "--terminal", FROM_TERM,
        "--json"
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.stdout and '"count": 0' not in res.stdout:
        print(f"[{time.strftime('%H:%M:%S')}] Checked inbox: {res.stdout[:200]}", flush=True)


def wait_for_h1_out(h1_out_path: str, poll_interval: int = 60, max_wait_s: int = 14400) -> bool:
    """Poll for h1_cnf.out.md up to max_wait_s seconds."""
    t0 = time.time()
    print(f"Waiting for {h1_out_path} ...", flush=True)
    while time.time() - t0 < max_wait_s:
        if os.path.exists(h1_out_path):
            print(f"Found {h1_out_path} after {time.time() - t0:.1f}s", flush=True)
            return True
        time.sleep(poll_interval)
    print(f"Timed out after {max_wait_s}s waiting for {h1_out_path}", flush=True)
    return False


def wait_for_solver_slot(max_concurrent: int = 2) -> None:
    """Ensure no more than max_concurrent solvers are running system-wide."""
    while True:
        try:
            res = subprocess.run(
                ["/bin/sh", "-c", "pgrep -f 'kissat|cadical|drat-trim' | wc -l"],
                capture_output=True, text=True, check=True
            )
            count = int(res.stdout.strip())
            if count <= max_concurrent:
                return
        except Exception:
            pass
        time.sleep(2)


def get_star_hash(mu: List[int], nu: List[int]) -> str:
    h = hashlib.sha256()
    h.update(repr(mu).encode())
    h.update(repr(nu).encode())
    return h.hexdigest()[:16]


def get_base_cnf(
    m: int,
    mu: List[int],
    nu: List[int],
    star_id: Optional[int],
    cache_dir: str,
    worktree_root: str
) -> Tuple[str, int, int]:
    """Build or retrieve cached base CNF for the given star.

    Returns (cnf_path, nvars, nclauses).
    """
    os.makedirs(cache_dir, exist_ok=True)
    if m == 7 and star_id is not None:
        tag = f"class_{star_id}"
    else:
        tag = f"m{m}_{get_star_hash(mu, nu)}"

    cnf_path = os.path.join(cache_dir, f"{tag}.cnf")
    map_path = os.path.join(cache_dir, f"{tag}.map.json")

    if not os.path.exists(cnf_path):
        c3b_cnf_script = os.path.join(worktree_root, "scripts/z2_c3b/c3b_cnf.py")
        if m == 7 and star_id is not None:
            cmd = [
                sys.executable, "-I", "-B", c3b_cnf_script,
                "--class-id", str(star_id),
                "--out", cnf_path,
                "--map", map_path
            ]
        else:
            star_file = os.path.join(cache_dir, f"{tag}_star.json")
            with open(star_file, "w") as f:
                json.dump({"m": m, "mu": mu, "nu": nu}, f)
            cmd = [
                sys.executable, "-I", "-B", c3b_cnf_script,
                "--star", star_file,
                "--out", cnf_path,
                "--map", map_path
            ]
        res = subprocess.run(cmd, capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(f"c3b_cnf failed for {tag}:\nSTDOUT: {res.stdout}\nSTDERR: {res.stderr}")

    # Read nvars, nclauses from CNF header
    nvars = 0
    nclauses = 0
    with open(cnf_path, "r") as f:
        for line in f:
            if line.startswith("p cnf"):
                parts = line.strip().split()
                nvars = int(parts[2])
                nclauses = int(parts[3])
                break

    return cnf_path, nvars, nclauses


def run_kissat(
    base_cnf_path: str,
    base_nvars: int,
    base_nclauses: int,
    m: int,
    pages: List[List[int]],
    kissat_bin: str,
    time_limit: int,
    temp_dir: str
) -> Tuple[str, float]:
    """Append unit clauses for pages, run Kissat, return (verdict, elapsed)."""
    n = 2 * m - 2
    W = get_W(n)
    num_W = len(W)
    num_page_bits = n * num_W

    page_sets = [set(p) for p in pages]

    # Build unit clauses
    unit_clauses: List[str] = []
    for x in range(n):
        for w in range(num_W):
            var = 1 + x * num_W + w
            lit = var if (w in page_sets[x]) else -var
            unit_clauses.append(f"{lit} 0\n")

    os.makedirs(temp_dir, exist_ok=True)
    temp_cnf = os.path.join(temp_dir, f"test_{os.getpid()}_{time.time_ns()}.cnf")

    total_clauses = base_nclauses + len(unit_clauses)
    with open(base_cnf_path, "r") as src_f, open(temp_cnf, "w") as dst_f:
        for line in src_f:
            if line.startswith("p cnf"):
                dst_f.write(f"p cnf {base_nvars} {total_clauses}\n")
            else:
                dst_f.write(line)
        dst_f.writelines(unit_clauses)

    wait_for_solver_slot(max_concurrent=2)

    cmd = [
        "nice", "-n", "10",
        kissat_bin,
        "--relaxed",
        f"--time={time_limit}",
        "-q",
        temp_cnf
    ]
    t0 = time.time()
    res = subprocess.run(cmd, capture_output=True, text=True)
    elapsed = time.time() - t0

    try:
        os.remove(temp_cnf)
    except OSError:
        pass

    rc = res.returncode
    if rc == 10:
        verdict = "SAT"
    elif rc == 20:
        verdict = "UNSAT"
    else:
        verdict = f"UNDECIDED({rc})"

    return verdict, elapsed


def generate_tests(
    classes: List[Dict[str, Any]],
    ctl_instances: List[Dict[str, Any]],
    seed: int = 12345
) -> List[Dict[str, Any]]:
    """Generate the suite of 2,600 test assignments (A)-(F)."""
    rng = random.Random(seed)

    # Law-passing classes at m = 7
    law_passing = [c for c in classes if tuple(c.get("pattern", [])) != (3, 3) and c.get("Nmin", -1) >= 0]

    tests: List[Dict[str, Any]] = []

    # (A) 300 uniform random page assignments at m = 7, on random law-passing classes
    W7 = get_W(12)
    num_W7 = len(W7)
    for i in range(300):
        cls = rng.choice(law_passing)
        pages = [[] for _ in range(12)]
        for x in range(12):
            for w in range(num_W7):
                if rng.random() < 0.5:
                    pages[x].append(w)
        tests.append({
            "kind": "A",
            "index": i,
            "m": 7,
            "star_id": cls["id"],
            "mu": cls["mu"],
            "nu": cls["nu"],
            "pages": pages,
        })

    # (B) 300 random at m = 7 satisfying D1
    for i in range(300):
        cls = rng.choice(law_passing)
        pages = [[] for _ in range(12)]
        for w in range(num_W7):
            x1, x2 = rng.sample(range(12), 2)
            pages[x1].append(w)
            pages[x2].append(w)
        for x in range(12):
            pages[x].sort()
        tests.append({
            "kind": "B",
            "index": i,
            "m": 7,
            "star_id": cls["id"],
            "mu": cls["mu"],
            "nu": cls["nu"],
            "pages": pages,
        })

    # (C) 400 random Phi at m = 7 that are bijections from W onto S
    for i in range(400):
        cls = rng.choice(law_passing)
        mu = cls["mu"]
        S = [(x, y) for x in range(12) for y in range(x + 1, 12) if y != mu[x]]
        rng.shuffle(S)
        pages = [[] for _ in range(12)]
        for w in range(num_W7):
            x, y = S[w]
            pages[x].append(w)
            pages[y].append(w)
        for x in range(12):
            pages[x].sort()
        tests.append({
            "kind": "C",
            "index": i,
            "m": 7,
            "star_id": cls["id"],
            "mu": cls["mu"],
            "nu": cls["nu"],
            "pages": pages,
        })

    # (D) 1,000 one-flip mutations of control instances at m = 11
    W11 = get_W(20)
    num_W11 = len(W11)
    ctl_sample_d = [rng.choice(ctl_instances) for _ in range(1000)]
    for i, inst in enumerate(ctl_sample_d):
        pages = [list(p) for p in inst["pages"]]
        rx = rng.randint(0, 19)
        rw = rng.randint(0, num_W11 - 1)
        if rw in pages[rx]:
            pages[rx].remove(rw)
        else:
            pages[rx].append(rw)
            pages[rx].sort()
        tests.append({
            "kind": "D",
            "index": i,
            "m": 11,
            "star_id": inst.get("entry_idx"),
            "mu": inst["mu"],
            "nu": inst["nu"],
            "pages": pages,
        })

    # (E) 500 D1-preserving swaps of control instances at m = 11: move w from H_x to H_y, with y not in Phi(w)
    ctl_sample_e = [rng.choice(ctl_instances) for _ in range(500)]
    for i, inst in enumerate(ctl_sample_e):
        pages = [list(p) for p in inst["pages"]]
        # pick a random w
        rw = rng.randint(0, num_W11 - 1)
        # find the two pages containing rw
        phi_w = [x for x in range(20) if rw in pages[x]]
        # pick one of them to remove
        src_x = rng.choice(phi_w)
        # pick y not in phi_w
        candidates = [y for y in range(20) if y not in phi_w]
        dst_y = rng.choice(candidates)
        pages[src_x].remove(rw)
        pages[dst_y].append(rw)
        pages[dst_y].sort()
        tests.append({
            "kind": "E",
            "index": i,
            "m": 11,
            "star_id": inst.get("entry_idx"),
            "mu": inst["mu"],
            "nu": inst["nu"],
            "pages": pages,
        })

    # (F) 100 unmutated control instances at m = 11
    ctl_sample_f = rng.sample(ctl_instances, 100)
    for i, inst in enumerate(ctl_sample_f):
        tests.append({
            "kind": "F",
            "index": i,
            "m": 11,
            "star_id": inst.get("entry_idx"),
            "mu": inst["mu"],
            "nu": inst["nu"],
            "pages": [list(p) for p in inst["pages"]],
        })

    return tests


def main() -> None:
    parser = argparse.ArgumentParser(description="Equivalence test runner")
    parser.add_argument("--h1-out", type=str,
                        default="scratch/hz2_p43/helper_out/h1_cnf.out.md",
                        help="Path to H1 output report")
    parser.add_argument("--poll", action="store_true",
                        help="Wait for H1 output report before starting")
    parser.add_argument("--classes", type=str,
                        default=os.path.expanduser("~/conway_scratch/isolated_line_20261104/kempty_classes.json"))
    parser.add_argument("--ctl-file", type=str,
                        default=os.path.expanduser("~/conway_scratch/c3b_20261104/h3_audit/ctl_pages.jsonl"))
    parser.add_argument("--out", type=str,
                        default=os.path.expanduser("~/conway_scratch/c3b_20261104/h3_audit/equiv.jsonl"))
    parser.add_argument("--cnf-cache", type=str,
                        default=os.path.expanduser("~/conway_scratch/c3b_20261104/h3_audit/cnf_cache"))
    parser.add_argument("--kissat", type=str, default="/opt/homebrew/bin/kissat")
    parser.add_argument("--time-limit", type=int, default=60)
    parser.add_argument("--max-tests", type=int, default=None,
                        help="Limit number of tests to run (for smoke testing)")
    args = parser.parse_args()

    worktree_root = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))

    if args.poll:
        if not wait_for_h1_out(os.path.join(worktree_root, args.h1_out)):
            sys.exit(f"Error: {args.h1_out} missing after wait budget.")

    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    temp_dir = os.path.join(args.cnf_cache, "tmp")
    os.makedirs(temp_dir, exist_ok=True)

    print("Loading classes and control instances ...", flush=True)
    with open(args.classes, "r") as f:
        classes = json.load(f)
    ctl_instances = []
    with open(args.ctl_file, "r") as f:
        for line in f:
            if line.strip():
                ctl_instances.append(json.loads(line))

    all_tests = generate_tests(classes, ctl_instances)
    if args.max_tests:
        all_tests = all_tests[:args.max_tests]

    # Resume capability: read existing results from args.out
    completed = set()
    summary_by_kind: Dict[str, Counter[str]] = {k: Counter() for k in ("A", "B", "C", "D", "E", "F")}
    disagreements = []

    if os.path.exists(args.out):
        with open(args.out, "r") as f:
            for line in f:
                if not line.strip():
                    continue
                row = json.loads(line)
                key = (row["kind"], row["index"])
                completed.add(key)
                kind = row["kind"]
                summary_by_kind[kind]["tested"] += 1
                if row.get("agree"):
                    summary_by_kind[kind]["agree"] += 1
                elif row.get("kissat_verdict", "").startswith("UNDECIDED"):
                    summary_by_kind[kind]["undecided"] += 1
                else:
                    summary_by_kind[kind]["disagree"] += 1
                    disagreements.append(row)

    print(f"Total tests in suite: {len(all_tests)}. Already completed: {len(completed)}.", flush=True)

    t_start = time.time()
    last_hb = time.time()
    with open(args.out, "a") as out_f:
        for i, t in enumerate(all_tests):
            key = (t["kind"], t["index"])
            if key in completed:
                continue

            now = time.time()
            if now - last_hb >= 240:
                send_heartbeat()
                check_inbox()
                last_hb = now

            # Run checker
            ok, viols = check(t["m"], t["mu"], t["nu"], t["pages"])
            checker_verdict = "SAT" if ok else "UNSAT"

            # Build / retrieve base CNF
            cnf_path, nvars, nclauses = get_base_cnf(
                t["m"], t["mu"], t["nu"], t["star_id"],
                args.cnf_cache, worktree_root
            )

            # Run Kissat
            kissat_verdict, elapsed = run_kissat(
                cnf_path, nvars, nclauses, t["m"], t["pages"],
                args.kissat, args.time_limit, temp_dir
            )

            if kissat_verdict in ("SAT", "UNSAT"):
                agree = (checker_verdict == kissat_verdict)
                status = "agree" if agree else "disagree"
            else:
                agree = False
                status = "undecided"

            summary_by_kind[t["kind"]]["tested"] += 1
            summary_by_kind[t["kind"]][status] += 1

            record = {
                "kind": t["kind"],
                "index": t["index"],
                "star_id": t["star_id"],
                "m": t["m"],
                "checker_verdict": checker_verdict,
                "kissat_verdict": kissat_verdict,
                "agree": agree,
                "seconds": round(elapsed, 4),
            }
            if not agree and status == "disagree":
                record["violations_sample"] = viols[:3]
                disagreements.append(record)

            out_f.write(json.dumps(record) + "\n")
            out_f.flush()

            if (i + 1) % 50 == 0 or (i + 1) == len(all_tests):
                print(
                    f"[{i+1}/{len(all_tests)}] Kind {t['kind']} #{t['index']}: "
                    f"chk={checker_verdict} sat={kissat_verdict} ({elapsed:.3f}s) "
                    f"status={status}",
                    flush=True
                )

    print("\n=== EQUIVALENCE TEST SUMMARY ===", flush=True)
    print(f"{'Kind':<6} {'Tested':<8} {'Agree':<8} {'Disagree':<10} {'Undecided':<10}")
    print("-" * 46)
    total_tested = 0
    total_agree = 0
    total_disagree = 0
    total_undecided = 0
    for k in ("A", "B", "C", "D", "E", "F"):
        c = summary_by_kind[k]
        tested = c["tested"]
        agr = c["agree"]
        dis = c["disagree"]
        und = c["undecided"]
        total_tested += tested
        total_agree += agr
        total_disagree += dis
        total_undecided += und
        print(f"{k:<6} {tested:<8} {agr:<8} {dis:<10} {und:<10}")
    print("-" * 46)
    print(f"{'TOTAL':<6} {total_tested:<8} {total_agree:<8} {total_disagree:<10} {total_undecided:<10}")

    if disagreements:
        print(f"\nDisagreements found ({len(disagreements)}):")
        for d in disagreements[:5]:
            print(" ", d)
    else:
        print("\n0 disagreements found across all tested instances.")


if __name__ == "__main__":
    main()
