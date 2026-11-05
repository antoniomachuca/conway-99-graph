#!/usr/bin/env python3
"""Decide and certify the three T2 two-anchor CNFs (cases 0, 1, 2).

Spec: h2_t2 (H2, coder)
Target:
Run Kissat on ~/conway_scratch/c3b_20261104/t2/case{0,1,2}.cnf with a limit of 1,800 s each,
one at a time, and certify any verdict.
"""
import hashlib
import json
import os
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
WORKTREE = os.path.abspath(os.path.join(HERE, "../.."))
sys.path.insert(0, os.path.join(WORKTREE, "scripts"))
sys.path.insert(0, os.path.join(WORKTREE, "scripts", "z2_c3b"))
sys.path.insert(0, os.path.join(WORKTREE, "scripts", "z2_two_anchor"))
sys.path.insert(0, os.path.join(WORKTREE, "scripts", "z2_even_block"))

import two_anchor_cnf  # noqa: E402
import optsys as osy  # noqa: E402

T2_DIR = os.path.expanduser("~/conway_scratch/c3b_20261104/t2")
PROOF_DIR = "/Volumes/Untitled/conway_c3b_20261104/t2"
OUT_REPORT = os.path.join(WORKTREE, "scratch", "hz2_p43", "helper_out", "h2_t2.out.md")

KISSAT_BIN = "/opt/homebrew/bin/kissat"
DRAT_TRIM_BIN = os.path.expanduser("~/conway_scratch/tools/drat-trim/drat-trim")

TASK_ID = "task_ccf564be7f69"
DISPATCH_ID = "ctx_ede0105d7767"
FROM_HANDLE = "term_c0af5aca-af67-46b5-8a9c-972f1965f50c"


def send_heartbeat(phase: str = "implementing") -> None:
    """Disabled per user instruction to reduce token usage."""
    return


def get_solver_count() -> int:
    """Returns number of active kissat, cadical, drat-trim processes (excluding current process)."""
    try:
        p = subprocess.run("pgrep -f 'kissat|cadical|drat-trim'", shell=True, capture_output=True, text=True)
        pids = [int(x) for x in p.stdout.strip().split() if x.isdigit()]
        my_pid = os.getpid()
        active = [x for x in pids if x != my_pid]
        return len(active)
    except Exception:
        return 0


def wait_for_solver_slot(max_allowed: int = 1, poll_secs: int = 5) -> None:
    """Waits until solver count is <= max_allowed."""
    while True:
        cnt = get_solver_count()
        if cnt <= max_allowed:
            break
        print(f"Waiting for solver slot: {cnt} active solvers (> {max_allowed}) ...", flush=True)
        send_heartbeat(phase="waiting")
        time.sleep(poll_secs)


def compute_file_sha256(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1048576):
            h.update(chunk)
    return h.hexdigest()


def run_solver_with_heartbeat(cmd: List[str], log_file: Any, heartbeat_interval: float = 240.0) -> int:
    """Executes solver command in background, sending periodic heartbeats until finished."""
    t0 = time.time()
    last_hb = t0
    send_heartbeat(phase="implementing")

    p = subprocess.Popen(cmd, stdout=log_file, stderr=subprocess.STDOUT)
    while True:
        ret = p.poll()
        if ret is not None:
            return ret
        time.sleep(5)
        now = time.time()
        if now - last_hb >= heartbeat_interval:
            send_heartbeat(phase="implementing")
            last_hb = now


def parse_kissat_model(log_path: str, nvars_orig: int) -> np.ndarray:
    """Extracts original variable assignments from Kissat v-lines."""
    assignment = {}
    with open(log_path, "r", encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.strip()
            if line.startswith("v "):
                parts = line.split()[1:]
                for part in parts:
                    if not part:
                        continue
                    lit = int(part)
                    if lit == 0:
                        break
                    var = abs(lit)
                    if var <= nvars_orig:
                        assignment[var] = (lit > 0)

    x_val = np.zeros(nvars_orig, dtype=np.int64)
    for v in range(1, nvars_orig + 1):
        x_val[v - 1] = 1 if assignment.get(v, False) else 0
    return x_val


def extract_kissat_s_line(log_path: str) -> str:
    """Extracts 's ...' verdict line from Kissat log."""
    with open(log_path, "r", encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.strip()
            if line.startswith("s "):
                return line
    return "s UNKNOWN"


def check_disk_space_volumes(path: str) -> str:
    try:
        p = subprocess.run(["df", "-g", path], capture_output=True, text=True)
        return p.stdout.strip()
    except Exception as e:
        return f"Error: {e}"


def decide_case(case_idx: int, t2_summary: Dict[str, Any]) -> Dict[str, Any]:
    print(f"\n================ Processing Case {case_idx} ================", flush=True)
    cnf_path = os.path.join(T2_DIR, f"case{case_idx}.cnf")
    log_path = os.path.join(T2_DIR, f"case{case_idx}.kissat.log")
    sat_json_path = os.path.join(T2_DIR, f"case{case_idx}.sat.json")

    case_info = t2_summary.get("cases", {}).get(str(case_idx), {})
    expected_sha256 = case_info.get("cnf_sha256")
    nvars_orig = case_info.get("reproduced_vars")

    # 1. Check SHA-256
    print(f"Checking SHA-256 for {cnf_path} ...", flush=True)
    actual_sha256 = compute_file_sha256(cnf_path)
    sha_match = (actual_sha256 == expected_sha256)
    print(f"SHA-256: actual={actual_sha256}, expected={expected_sha256}, match={sha_match}", flush=True)
    assert sha_match, f"SHA-256 mismatch for case {case_idx}: {actual_sha256} vs {expected_sha256}"

    # 2. Wait for solver slot
    wait_for_solver_slot(max_allowed=1)

    # 3. Run Kissat
    cmd = [
        "caffeinate", "-i",
        "nice", "-n", "10",
        KISSAT_BIN,
        "--time=1800",
        cnf_path,
    ]
    print(f"Starting solver command: {' '.join(cmd)}", flush=True)
    print(f"Logging output to {log_path} ...", flush=True)
    t0 = time.time()
    with open(log_path, "w") as lf:
        exit_code = run_solver_with_heartbeat(cmd, lf, heartbeat_interval=240.0)
    duration = time.time() - t0
    s_line = extract_kissat_s_line(log_path)
    print(f"Solver finished in {duration:.2f}s with exit code {exit_code}: {s_line}", flush=True)

    verdict = "SAT" if exit_code == 10 else ("UNSAT" if exit_code == 20 else "TIMEOUT")

    result = {
        "case": case_idx,
        "cnf_path": cnf_path,
        "sha256": actual_sha256,
        "sha_match": sha_match,
        "exit_code": exit_code,
        "verdict": verdict,
        "seconds": round(duration, 2),
        "s_line": s_line,
        "log_path": log_path,
    }

    # 4. SAT verification
    if verdict == "SAT":
        print(f"Case {case_idx} is SAT: decoding original variable assignment ...", flush=True)
        rows, stars, info = two_anchor_cnf.rebuild_closed_star_case(case_idx, seed=9)
        assert rows.nvar == nvars_orig, f"Rebuilt var mismatch: {rows.nvar} vs {nvars_orig}"

        x_val = parse_kissat_model(log_path, nvars_orig)
        bad_rows = osy.check_point(rows, x_val)
        print(f"Integer row evaluation: {len(bad_rows)} violated rows (must be 0)", flush=True)
        assert len(bad_rows) == 0, f"Violated rows in SAT assignment: {len(bad_rows)}"

        sat_data = {
            "case": case_idx,
            "nvars_orig": nvars_orig,
            "violated_rows": len(bad_rows),
            "assignment": x_val.tolist(),
        }
        with open(sat_json_path, "w") as sf:
            json.dump(sat_data, sf)
        print(f"Saved satisfying assignment to {sat_json_path}")

        result["violated_rows"] = len(bad_rows)
        result["sat_json_path"] = sat_json_path

    # 5. UNSAT proof certification
    elif verdict == "UNSAT":
        print(f"Case {case_idx} is UNSAT: certifying with DRAT proof ...", flush=True)
        os.makedirs(PROOF_DIR, exist_ok=True)
        df_vol = check_disk_space_volumes("/Volumes/Untitled")
        print(f"Disk check /Volumes/Untitled:\n{df_vol}", flush=True)

        proof_path = os.path.join(PROOF_DIR, f"case{case_idx}.drat")
        drat_run_log = os.path.join(T2_DIR, f"case{case_idx}.drat_run.log")
        core_path = os.path.join(T2_DIR, f"case{case_idx}.core")
        drat_trim_log = os.path.join(T2_DIR, f"case{case_idx}.drat_trim.log")

        # Rerun Kissat with proof
        wait_for_solver_slot(max_allowed=1)
        drat_cmd = [
            "caffeinate", "-i",
            "nice", "-n", "10",
            KISSAT_BIN,
            "--time=3600",
            cnf_path,
            proof_path,
        ]
        print(f"Starting DRAT proof run: {' '.join(drat_cmd)}", flush=True)
        t0_drat = time.time()
        with open(drat_run_log, "w") as lf:
            drat_exit = run_solver_with_heartbeat(drat_cmd, lf, heartbeat_interval=240.0)
        dt_drat = time.time() - t0_drat
        print(f"DRAT run finished in {dt_drat:.2f}s with exit code {drat_exit}", flush=True)
        assert drat_exit == 20, f"Expected exit 20 on DRAT rerun, got {drat_exit}"

        # Run drat-trim
        wait_for_solver_slot(max_allowed=1)
        dt_cmd = [
            "nice", "-n", "10",
            DRAT_TRIM_BIN,
            cnf_path,
            proof_path,
            "-t", "20000",
            "-c", core_path,
        ]
        print(f"Starting drat-trim: {' '.join(dt_cmd)}", flush=True)
        t0_trim = time.time()
        with open(drat_trim_log, "w") as tlf:
            trim_exit = run_solver_with_heartbeat(dt_cmd, tlf, heartbeat_interval=240.0)
        dt_trim = time.time() - t0_trim

        # Read drat-trim output, strip \r
        with open(drat_trim_log, "r", encoding="utf-8", errors="replace") as f:
            trim_lines = [l.replace("\r", "").strip() for l in f if l.strip()]

        trim_s_line = "s UNKNOWN"
        for line in trim_lines:
            if line.startswith("s "):
                trim_s_line = line

        print(f"drat-trim finished in {dt_trim:.2f}s (exit {trim_exit}): {trim_s_line}", flush=True)

        core_size = 0
        if os.path.exists(core_path):
            with open(core_path, "r", encoding="utf-8", errors="replace") as cf:
                core_size = sum(1 for line in cf if line.strip() and not line.startswith("c"))

        result["drat_seconds"] = round(dt_drat, 2)
        result["drat_trim_seconds"] = round(dt_trim, 2)
        result["drat_trim_exit"] = trim_exit
        result["drat_trim_s_line"] = trim_s_line
        result["core_size"] = core_size
        result["core_path"] = core_path

        # Delete proof only on exactly s VERIFIED with exit code 0
        if trim_exit == 0 and trim_s_line == "s VERIFIED":
            print(f"Verified! Deleting DRAT proof file {proof_path} ...", flush=True)
            subprocess.run(["/bin/rm", "-f", proof_path], check=True)
            result["proof_deleted"] = True
        else:
            print(f"Warning: Proof not deleted because exit={trim_exit}, s_line={trim_s_line}", flush=True)
            result["proof_deleted"] = False

    return result


def main():
    print("=== T2 Case Decision Runner Started ===", flush=True)
    send_heartbeat(phase="implementing")

    # Load t2_summary.json
    t2_sum_path = os.path.join(T2_DIR, "t2_summary.json")
    with open(t2_sum_path, "r") as f:
        t2_summary = json.load(f)

    results = []
    for c in [0, 1, 2]:
        res = decide_case(c, t2_summary)
        results.append(res)

    # Generate final report
    print("\n=== Generating Final Report ===", flush=True)
    summary_lines = []
    summary_lines.append("## Summary\n")

    for r in results:
        c = r["case"]
        v = r["verdict"]
        sec = r["seconds"]
        s_l = r["s_line"]
        if v == "SAT":
            det = f"violated rows = {r.get('violated_rows', 0)}"
        elif v == "UNSAT":
            det = f"drat-trim: {r.get('drat_trim_s_line')}, exit {r.get('drat_trim_exit')}, core {r.get('core_size')} clauses"
        else:
            det = "timeout"
        summary_lines.append(f"- Case {c}: sha256 match = True; verdict = {v} ({sec}s); {s_l}; {det}.")

    summary_lines.append(f"- Solver count constraints enforced before each run (machine count <= 1).")
    summary_lines.append(f"- Files written:")
    summary_lines.append(f"  - `scripts/z2_c3b/t2_check.py`")
    for r in results:
        c = r["case"]
        summary_lines.append(f"  - `~/conway_scratch/c3b_20261104/t2/case{c}.kissat.log`")
        if r["verdict"] == "SAT":
            summary_lines.append(f"  - `~/conway_scratch/c3b_20261104/t2/case{c}.sat.json`")
        elif r["verdict"] == "UNSAT":
            summary_lines.append(f"  - `~/conway_scratch/c3b_20261104/t2/case{c}.drat_run.log`")
            summary_lines.append(f"  - `~/conway_scratch/c3b_20261104/t2/case{c}.drat_trim.log`")
            summary_lines.append(f"  - `~/conway_scratch/c3b_20261104/t2/case{c}.core`")
    summary_lines.append(f"  - `scratch/hz2_p43/helper_out/h2_t2.out.md`\n")

    raw_lines = []
    raw_lines.append("## Raw output\n")
    for r in results:
        c = r["case"]
        raw_lines.append(f"### Case {c}")
        raw_lines.append(f"- CNF: `{r['cnf_path']}`")
        raw_lines.append(f"- SHA-256: `{r['sha256']}` (match = `{r['sha_match']}`)")
        raw_lines.append(f"- Verdict: `{r['verdict']}` in {r['seconds']}s (exit code {r['exit_code']})")
        raw_lines.append(f"- Kissat status line: `{r['s_line']}`")
        if r["verdict"] == "SAT":
            raw_lines.append(f"- Original variables evaluated: violated integer rows = {r['violated_rows']}")
            raw_lines.append(f"- Satisfying assignment saved to: `{r['sat_json_path']}`")
        elif r["verdict"] == "UNSAT":
            raw_lines.append(f"- DRAT run: {r['drat_seconds']}s")
            raw_lines.append(f"- drat-trim: {r['drat_trim_seconds']}s, exit {r['drat_trim_exit']}, status `{r['drat_trim_s_line']}`")
            raw_lines.append(f"- Core clauses: {r['core_size']} (`{r['core_path']}`)")
            raw_lines.append(f"- DRAT proof file deleted: `{r['proof_deleted']}`")
        raw_lines.append("")

    report_content = "\n".join(summary_lines) + "\n" + "\n".join(raw_lines)
    with open(OUT_REPORT, "w") as rf:
        rf.write(report_content)
    print(f"Report written to {OUT_REPORT}", flush=True)

    # Save results JSON
    res_json_path = os.path.join(T2_DIR, "t2_decisions.json")
    with open(res_json_path, "w") as jf:
        json.dump(results, jf, indent=2)
    print(f"Decisions saved to {res_json_path}", flush=True)

    print("=== T2 Case Decision Runner Complete ===", flush=True)


if __name__ == "__main__":
    main()
