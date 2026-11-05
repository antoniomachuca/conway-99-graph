#!/usr/bin/env python3
"""Runner that compiles C3b CNFs and runs Kissat on star classes.

Spec: h1_cnf (H1, coder)
"""
import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import threading
import time
from typing import Any, Dict, List, Optional, Set, Tuple

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "../..")))
from scripts.z2_c3b.c3b_cnf import build, compute_sha256, get_canonical_W, write_dimacs

KISSAT_BIN = "/opt/homebrew/bin/kissat"
DRAT_TRIM_BIN = os.path.expanduser("~/conway_scratch/tools/drat-trim/drat-trim")
CLASSES_JSON = os.path.expanduser("~/conway_scratch/isolated_line_20261104/kempty_classes.json")
DEFAULT_CNF_DIR = os.path.expanduser("~/conway_scratch/c3b_20261104/cnf")
DEFAULT_DRAT_DIR = os.path.expanduser("~/conway_scratch/c3b_20261104/drat")


def get_kissat_version() -> str:
    try:
        out = subprocess.check_output([KISSAT_BIN, "--version"], text=True)
        return out.strip()
    except Exception:
        return "4.0.4"


def check_disk_space_free_gb() -> float:
    st = os.statvfs("/")
    return (st.f_bavail * st.f_frsize) / (1024**3)


def wait_for_solver_slot(max_running: int = 2) -> None:
    """Ensures solver process count is strictly less than max_running before starting."""
    while True:
        try:
            out = subprocess.check_output(
                ["pgrep", "-f", "kissat|cadical|drat-trim"], text=True
            )
            count = len([line for line in out.strip().split("\n") if line.strip()])
        except subprocess.CalledProcessError:
            count = 0
        if count < max_running:
            break
        time.sleep(2)


def is_law_passing(c: Dict[str, Any]) -> bool:
    pat = tuple(c.get("pattern", []))
    nmin = c.get("Nmin")
    return pat != (3, 3) and nmin is not None and nmin >= 0


def parse_kissat_solution(stdout: str, num_page_vars: int, num_W: int, n: int) -> List[List[int]]:
    """Extracts pages from Kissat v lines for SAT instances."""
    true_vars: Set[int] = set()
    for line in stdout.splitlines():
        if line.startswith("v "):
            for tok in line[2:].strip().split():
                try:
                    val = int(tok)
                    if val > 0 and val <= num_page_vars:
                        true_vars.add(val)
                except ValueError:
                    pass

    pages: List[List[int]] = [[] for _ in range(n)]
    for v in sorted(true_vars):
        v0 = v - 1
        x = v0 // num_W
        w = v0 % num_W
        if 0 <= x < n:
            pages[x].append(w)
    return pages


def count_core_clauses(core_path: str) -> int:
    if not os.path.exists(core_path):
        return 0
    count = 0
    with open(core_path, "r") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("c") or line.startswith("p "):
                continue
            count += 1
    return count


def run_one_class(
    cid: Any,
    mu: List[int],
    nu: List[int],
    time_limit: int,
    drat: bool,
    kissat_version: str,
    cnf_dir: str,
    drat_dir: str,
    max_running_solvers: int = 2,
    min_disk_free_gb: float = 7.0,
    kissat_log_dir: Optional[str] = None,
) -> Dict[str, Any]:
    os.makedirs(cnf_dir, exist_ok=True)
    os.makedirs(drat_dir, exist_ok=True)

    cnf_path = os.path.join(cnf_dir, f"c{cid}.cnf")
    map_path = os.path.join(cnf_dir, f"c{cid}.map.json")

    m = 7
    n = 12
    W, _ = get_canonical_W(n)
    num_W = len(W)

    nvars, clauses, segments = build(m, mu, nu)
    write_dimacs(cnf_path, nvars, clauses)
    cnf_sha = compute_sha256(cnf_path)

    map_data = {
        "m": m,
        "n": n,
        "W": W,
        "nvars": nvars,
        "nclauses": len(clauses),
        "segments": segments,
        "sha256": cnf_sha,
    }
    with open(map_path, "w") as f:
        json.dump(map_data, f, indent=2)

    proof_path = os.path.join(drat_dir, f"c{cid}.drat") if drat else None
    core_path = os.path.join(drat_dir, f"c{cid}.core.cnf") if drat else None

    # Before solver launch, check disk and wait for solver slot
    if drat and proof_path:
        free_gb = check_disk_space_free_gb()
        if free_gb < min_disk_free_gb:
            raise RuntimeError(f"Fewer than {min_disk_free_gb} GiB free on / before starting solver with DRAT: {free_gb:.2f} GiB")

    wait_for_solver_slot(max_running=max_running_solvers)

    cmd = ["nice", "-n", "10", KISSAT_BIN, f"--time={time_limit}"]
    if drat and proof_path:
        cmd.extend([cnf_path, proof_path])
    else:
        cmd.append(cnf_path)

    cmd_str = " ".join(cmd)
    t0 = time.time()
    res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    elapsed = time.time() - t0

    s_line = None
    for line in res.stdout.splitlines():
        if line.startswith("s "):
            s_line = line.strip()

    if res.returncode == 10 or (s_line and "SATISFIABLE" in s_line and "UNSATISFIABLE" not in s_line):
        verdict = "SAT"
    elif res.returncode == 20 or (s_line and "UNSATISFIABLE" in s_line):
        verdict = "UNSAT"
    else:
        verdict = "TIMEOUT"

    conflicts = None
    decisions = None
    process_time = None
    restarts = None
    rephased = None
    last_summary_line = None

    for line in res.stdout.splitlines():
        m = re.match(r"^c\s+conflicts:\s+(\d+)", line)
        if m:
            conflicts = int(m.group(1))
        m = re.match(r"^c\s+decisions:\s+(\d+)", line)
        if m:
            decisions = int(m.group(1))
        m = re.search(r"^c\s+process-time:\s+.*?\s+([\d\.]+)\s+seconds", line)
        if m:
            process_time = float(m.group(1))
        m = re.match(r"^c\s+restarts:\s+(\d+)", line)
        if m:
            restarts = int(m.group(1))
        m = re.match(r"^c\s+rephased:\s+(\d+)", line)
        if m:
            rephased = int(m.group(1))
        if ("restarts" in line or "rephased" in line) and not line.startswith("c ---"):
            last_summary_line = line.strip()

    row: Dict[str, Any] = {
        "id": cid,
        "nvars": nvars,
        "nclauses": len(clauses),
        "cnf_sha256": cnf_sha,
        "verdict": verdict,
        "seconds": round(elapsed, 3),
        "conflicts": conflicts,
        "decisions": decisions,
        "process_time": process_time,
        "restarts": restarts,
        "rephased": rephased,
        "kissat_version": kissat_version,
        "command": cmd_str,
    }
    if last_summary_line:
        row["last_summary_line"] = last_summary_line

    if kissat_log_dir:
        os.makedirs(kissat_log_dir, exist_ok=True)
        log_file = os.path.join(kissat_log_dir, f"long_{cid}.kissat.log")
        with open(log_file, "w") as f:
            f.write(res.stdout)
        row["kissat_log_path"] = log_file

    if verdict == "SAT":
        row["pages"] = parse_kissat_solution(res.stdout, n * num_W, num_W, n)

    if verdict == "UNSAT" and drat and proof_path and os.path.exists(proof_path):
        wait_for_solver_slot(max_running=max_running_solvers)
        drat_cmd = [
            "nice", "-n", "10",
            DRAT_TRIM_BIN,
            cnf_path,
            proof_path,
            "-t", "20000",
            "-c", core_path,
        ]
        dt_res = subprocess.run(drat_cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        dt_stdout = dt_res.stdout.replace("\r", "")
        dt_s_line = None
        for line in dt_stdout.splitlines():
            if line.startswith("s "):
                dt_s_line = line.strip()

        row["drat_exit_code"] = dt_res.returncode
        row["drat_s_line"] = dt_s_line
        row["core_path"] = core_path
        row["core_clauses"] = count_core_clauses(core_path)

        if dt_res.returncode == 0 and dt_s_line == "s VERIFIED":
            try:
                from scripts.z2_c3b.core_map import map_core
                core_info = map_core(cnf_path, map_path, core_path)
                row["core_segments"] = core_info.get("segment_counts", {})
                if kissat_log_dir:
                    core_json_path = os.path.join(kissat_log_dir, f"core_{cid}.json")
                    with open(core_json_path, "w") as f:
                        json.dump(core_info, f, indent=2)
                    row["core_json_path"] = core_json_path
            except Exception as e:
                row["core_map_error"] = str(e)

            try:
                os.remove(proof_path)
            except OSError:
                pass
            row["proof_kept"] = False
        else:
            row["proof_kept"] = True

    return row


def main() -> None:
    parser = argparse.ArgumentParser(description="C3b star class SAT runner")
    sel_group = parser.add_mutually_exclusive_group(required=True)
    sel_group.add_argument("--ids", type=str, help="Comma-separated class IDs, e.g. 7,9,21")
    sel_group.add_argument("--pilot", action="store_true", help="Pilot classes among ids 0-39 (31 classes)")
    sel_group.add_argument("--all", action="store_true", help="All law-passing classes (2,848 classes)")
    sel_group.add_argument("--stars", type=str, help="Path to JSONL file containing stars with {id, mu, nu}")

    parser.add_argument("--limit", type=int, default=None, help="Limit number of items to process")
    parser.add_argument("--time", type=int, default=300, help="Kissat time limit in seconds")
    parser.add_argument("--jobs", type=int, default=1, help="Number of parallel jobs (max 2)")
    parser.add_argument("--drat", action="store_true", help="Generate and trim DRAT proof on UNSAT")
    parser.add_argument("--out", type=str, required=True, help="Output JSONL path")
    parser.add_argument("--classes-file", type=str, default=CLASSES_JSON, help="Path to kempty_classes.json")
    parser.add_argument("--cnf-dir", type=str, default=DEFAULT_CNF_DIR, help="Directory to save CNFs")
    parser.add_argument("--drat-dir", type=str, default=DEFAULT_DRAT_DIR, help="Directory to save DRAT proofs")
    parser.add_argument("--kissat-log-dir", type=str, default=None, help="Directory to save raw Kissat logs")
    parser.add_argument("--max-solvers", type=int, default=2, help="Max running solvers before starting (count must be < max_solvers)")

    args = parser.parse_args()

    if args.jobs > 2:
        sys.stderr.write("Error: --jobs > 2 is refused by specification.\n")
        sys.exit(1)

    if args.stars:
        selected_classes: List[Dict[str, Any]] = []
        with open(args.stars, "r") as f:
            for line in f:
                line = line.strip()
                if line:
                    selected_classes.append(json.loads(line))
        if args.limit:
            selected_classes = selected_classes[:args.limit]
    else:
        with open(args.classes_file, "r") as f:
            classes = json.load(f)

        if args.pilot:
            selected_classes = [c for c in classes[:40] if is_law_passing(c)]
            assert len(selected_classes) == 31, f"Expected 31 pilot classes, got {len(selected_classes)}"
            pilot_ids = {c["id"] for c in selected_classes}
            required_ids = [7, 9, 21, 23, 24, 26, 28, 32]
            for req in required_ids:
                assert req in pilot_ids, f"Required pilot class {req} missing"
        elif args.all:
            selected_classes = [c for c in classes if is_law_passing(c)]
            assert len(selected_classes) == 2848, f"Expected 2848 law-passing classes, got {len(selected_classes)}"
        else:
            req_ids = {int(x.strip()) for x in args.ids.split(",") if x.strip()}
            id_to_class = {c["id"]: c for c in classes}
            selected_classes = [id_to_class[i] for i in sorted(req_ids)]

        if args.limit:
            selected_classes = selected_classes[:args.limit]

    # Resume support: read already completed IDs from args.out
    completed_ids: Set[int] = set()
    if os.path.exists(args.out):
        with open(args.out, "r") as f:
            for line in f:
                line = line.strip()
                if line:
                    try:
                        row = json.loads(line)
                        completed_ids.add(row["id"])
                    except Exception:
                        pass

    kissat_ver = get_kissat_version()
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)

    kissat_log_dir = args.kissat_log_dir
    if not kissat_log_dir and "long" in os.path.basename(args.out):
        kissat_log_dir = os.path.dirname(os.path.abspath(args.out))

    remaining_classes = [c for c in selected_classes if c["id"] not in completed_ids]
    print(f"Total selected classes: {len(selected_classes)}, already completed: {len(completed_ids)}, remaining: {len(remaining_classes)}")

    write_lock = threading.Lock()

    def process_class(c: Dict[str, Any]) -> None:
        cid = c["id"]
        print(f"Running class {cid} ...", flush=True)
        # Start only if machine solver count is strictly less than max_solvers
        row = run_one_class(
            cid,
            c["mu"],
            c["nu"],
            args.time,
            args.drat,
            kissat_ver,
            args.cnf_dir,
            args.drat_dir,
            max_running_solvers=args.max_solvers,
            min_disk_free_gb=7.0 if args.drat else 6.0,
            kissat_log_dir=kissat_log_dir,
        )
        with write_lock:
            with open(args.out, "a") as out_f:
                out_f.write(json.dumps(row) + "\n")
                out_f.flush()
            completed_ids.add(cid)
            print(f"Class {cid}: verdict={row['verdict']}, seconds={row['seconds']}", flush=True)

    if args.jobs > 1:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as executor:
            futures = [executor.submit(process_class, c) for c in remaining_classes]
            concurrent.futures.wait(futures)
    else:
        for c in remaining_classes:
            process_class(c)


if __name__ == "__main__":
    main()
