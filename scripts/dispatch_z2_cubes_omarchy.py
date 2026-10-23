#!/usr/bin/env python3
"""Multi-Threaded Remote Dispatch and Certification Pipeline on 'omarchy'.

Dispatches and manages the solving and DRAT verification of the 456 cube sub-problems
for the 12 surviving hZ2 subcases on the 16 hardware threads of the remote cluster node:
    antoniomachuca@100.124.116.26:~/conway_kit/z2_cubes12

Hardware & Tooling on omarchy:
- CPU: Intel Core i9-9900KF @ 3.60GHz (16 logical threads)
- RAM: 32 GB (28 GB available) + 62 GB swap
- CaDiCaL: ~/conway_kit/tools/cadical/build/cadical (v1.9.5)
- drat-trim: ~/conway_kit/tools/drat-trim/drat-trim
- Base CNFs: ~/conway_kit/z2b_lean_20261017/ (sha256 checked)

Operational Modes:
- --setup   : Deploys tooling, base CNF symlinks, and worker harness to omarchy.
- --run     : Launches 16-worker pool under nice 10 in background.
- --status  : Live monitoring dashboard (solved, verified, active threads, load).
- --collect : Rsyncs certificates, cores, and audit manifests back to local repo.
- --stop    : Gracefully terminates remote worker pool and solver processes.

Status: COMPILED / PRODUCTION DISPATCH HARNESS.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.export_z2_cubes12 import (
    REMAINING_SUBCASE_TUPLES,
    compute_subcase_info,
    subcase_name,
)

REMOTE_HOST = "antoniomachuca@100.124.116.26"
REMOTE_WORK_DIR = "~/conway_kit/z2_cubes12"
REMOTE_BASE_DIR = "~/conway_kit/z2b_lean_20261017"
REMOTE_CADICAL = "~/conway_kit/tools/cadical/build/cadical"
REMOTE_DRAT_TRIM = "~/conway_kit/tools/drat-trim/drat-trim"
DEFAULT_LOCAL_PROOF_DIR = REPO_ROOT / "proofs" / "z2_cubes12" / "remote"


def run_ssh(cmd: str, timeout: Optional[int] = None) -> subprocess.CompletedProcess[str]:
    """Execute command over SSH on omarchy."""
    ssh_cmd = [
        "ssh",
        "-o",
        "BatchMode=yes",
        "-o",
        "ConnectTimeout=10",
        REMOTE_HOST,
        cmd,
    ]
    return subprocess.run(ssh_cmd, capture_output=True, text=True, timeout=timeout)


def run_scp_upload(local_path: Path, remote_dest: str) -> None:
    """Upload file to omarchy via scp."""
    cmd = [
        "scp",
        "-o",
        "BatchMode=yes",
        "-o",
        "ConnectTimeout=10",
        str(local_path),
        f"{REMOTE_HOST}:{remote_dest}",
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"SCP upload failed: {proc.stderr}")


def generate_remote_worker_script() -> str:
    """Generate standalone omarchy_worker.py Python script to run on omarchy."""
    return '''#!/usr/bin/env python3
"""omarchy_worker.py: High-throughput 16-worker pool for Z2 cubes on omarchy."""

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

WORK_DIR = Path(os.path.expanduser("~/conway_kit/z2_cubes12"))
BASE_DIR = WORK_DIR / "base"
RUN_DIR = WORK_DIR / "run"
PROOF_DIR = WORK_DIR / "proofs"
LOG_DIR = WORK_DIR / "logs"
CADICAL_BIN = Path(os.path.expanduser("~/conway_kit/tools/cadical/build/cadical"))
DRAT_TRIM_BIN = Path(os.path.expanduser("~/conway_kit/tools/drat-trim/drat-trim"))
# sha256 of the Lean export (lake exe z2cnf2), recorded and checked at upload time
EXPECTED_SHA_FILE = Path(os.path.expanduser("~/conway_kit/z2b_lean_20261017/sha256.txt"))

STATUS_FILE = WORK_DIR / "worker_status.json"
PROGRESS_LOG = WORK_DIR / "progress.log"


def log(msg: str):
    timestamp = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime())
    line = f"[{timestamp}] {msg}"
    print(line, flush=True)
    with open(PROGRESS_LOG, "a", encoding="utf-8") as f:
        f.write(line + "\\n")


def compute_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1024 * 1024):
            h.update(chunk)
    return h.hexdigest()


def solve_task(task: dict) -> dict:
    subcase = task["subcase"]
    cube_idx = task["cube_idx"]
    cube_lits = task["cube_lits"]
    tag = f"{subcase}_cube_{cube_idx:02d}"

    base_cnf = BASE_DIR / f"{subcase}.cnf"
    if not base_cnf.exists():
        return {"tag": tag, "status": "ERROR", "error": f"Missing base CNF: {base_cnf}"}

    cnf_path = RUN_DIR / f"{tag}.cnf"
    drat_path = PROOF_DIR / f"{tag}.drat"
    core_path = PROOF_DIR / f"{tag}.core.cnf"
    solver_log = LOG_DIR / f"{tag}.solver.log"
    check_log = LOG_DIR / f"{tag}.check.log"

    # Build standalone CNF
    extra = len(cube_lits)
    with open(base_cnf, "r") as fin, open(cnf_path, "w") as fout:
        header_done = False
        for line in fin:
            if not header_done and line.startswith("p cnf "):
                parts = line.split()
                fout.write(f"p cnf {parts[2]} {int(parts[3]) + extra}\\n")
                header_done = True
            else:
                fout.write(line)
        for lit in cube_lits:
            fout.write(f"{lit} 0\\n")

    use_drat = task.get("drat", True)
    cnf_sha = compute_sha256(cnf_path)
    cmd_solve = [str(CADICAL_BIN), str(cnf_path)]
    if use_drat:
        cmd_solve = [str(CADICAL_BIN), "--binary=false", str(cnf_path), str(drat_path)]

    t0_solve = time.time()
    try:
        proc = subprocess.run(
            cmd_solve,
            capture_output=True,
            text=True,
            timeout=task.get("timeout", 3600),
        )
        wall_time = time.time() - t0_solve
        ret = proc.returncode
        out = proc.stdout + "\\n" + proc.stderr
    except subprocess.TimeoutExpired:
        wall_time = time.time() - t0_solve
        ret = 124
        out = "s UNKNOWN (timeout)"

    solver_log.write_text(out, encoding="utf-8")

    status = "UNKNOWN"
    verified = False
    core_clauses = 0

    if ret == 20 and not use_drat:
        status = "UNSATISFIABLE"
    elif ret == 20:
        status = "UNSATISFIABLE"
        # Run drat-trim
        t0_audit = time.time()
        try:
            audit = subprocess.run(
                [str(DRAT_TRIM_BIN), str(cnf_path), str(drat_path), "-c", str(core_path)],
                capture_output=True,
                text=True,
                timeout=task.get("timeout", 3600),
            )
            audit_out = audit.stdout + "\\n" + audit.stderr
            audit_rc = audit.returncode
            if "s VERIFIED" in audit.stdout and audit_rc == 0:
                verified = True
            for line in audit.stdout.splitlines():
                if "clauses in core" in line:
                    m = re.search(r"c\\s+(\\d+)\\s+of", line)
                    if m:
                        core_clauses = int(m.group(1))
        except subprocess.TimeoutExpired:
            audit_out = "c drat-trim timed out"
            audit_rc = 124

        check_log.write_text(audit_out, encoding="utf-8")

    elif ret == 10:
        status = "SATISFIABLE"
        log(f"CRITICAL: {tag} returned SATISFIABLE! Model found!")

    # Clean CNF to save disk; a proof of a run without verdict is useless
    if cnf_path.exists():
        cnf_path.unlink()
    if status != "UNSATISFIABLE" and drat_path.exists():
        drat_path.unlink()

    drat_sha = compute_sha256(drat_path) if drat_path.exists() else None
    core_sha = compute_sha256(core_path) if core_path.exists() else None

    res = {
        "tag": tag,
        "subcase": subcase,
        "cube_idx": cube_idx,
        "status": status,
        "drat": use_drat,
        "verified": verified,
        "cnf_sha256": cnf_sha,
        "solve_time_s": wall_time,
        "core_clauses": core_clauses,
        "drat_sha256": drat_sha,
        "core_sha256": core_sha,
    }
    log(f"DONE: {tag} -> {status} (verified={verified}, core={core_clauses}, time={wall_time:.1f}s)")
    return res


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tasks-file", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=16)
    parser.add_argument("--timeout", type=int, default=3600)
    parser.add_argument("--no-drat", action="store_true")
    parser.add_argument("--status-file", type=Path, default=STATUS_FILE)
    args = parser.parse_args()

    RUN_DIR.mkdir(parents=True, exist_ok=True)
    PROOF_DIR.mkdir(parents=True, exist_ok=True)
    LOG_DIR.mkdir(parents=True, exist_ok=True)

    with open(args.tasks_file, "r") as f:
        tasks = json.load(f)

    for t in tasks:
        t["timeout"] = args.timeout
        t["drat"] = not args.no_drat

    expected = {}
    for line in EXPECTED_SHA_FILE.read_text().splitlines():
        parts = line.split()
        if len(parts) == 2:
            expected[parts[1]] = parts[0]
    for name in sorted({t["subcase"] for t in tasks}):
        got = compute_sha256(BASE_DIR / f"{name}.cnf")
        if expected.get(f"{name}.cnf") != got:
            log(f"ABORT: base CNF sha256 mismatch for {name}: {got} vs {expected.get(name + '.cnf')}")
            sys.exit(2)
    log(f"Base CNF sha256 matches {EXPECTED_SHA_FILE} for all subcases of {len(tasks)} tasks")

    total = len(tasks)
    log(f"Starting omarchy worker pool: {total} tasks across {args.workers} workers...")

    results = []
    completed = 0
    t0_start = time.time()

    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as executor:
        futures = {executor.submit(solve_task, t): t["tag"] for t in tasks}
        for future in concurrent.futures.as_completed(futures):
            tag = futures[future]
            try:
                r = future.result()
                results.append(r)
                completed += 1
                if r["status"] == "SATISFIABLE":
                    log("EMERGENCY STOP: SAT found, cancelling pending futures.")
                    executor.shutdown(wait=False, cancel_futures=True)
                    break
            except Exception as e:
                log(f"ERROR on {tag}: {e}")
                results.append({"tag": tag, "status": "ERROR", "error": str(e)})

            # Update live status file
            with open(args.status_file, "w") as f:
                json.dump({
                    "total": total,
                    "completed": completed,
                    "remaining": total - completed,
                    "elapsed_s": time.time() - t0_start,
                    "verified_unsat": sum(1 for x in results if x.get("verified")),
                    "results": results,
                }, f, indent=2)

    log(f"Pool finished. {completed}/{total} tasks processed in {time.time() - t0_start:.1f}s.")


if __name__ == "__main__":
    main()
'''


def setup_remote(base_dir: Optional[Path] = None) -> None:
    """Setup directories, symlinks, and scripts on omarchy."""
    print(">>> 1. Creating directories on omarchy...")
    cmd_mkdir = f"mkdir -p {REMOTE_WORK_DIR}/{{base,cubes,proofs,logs,run}}"
    res = run_ssh(cmd_mkdir)
    if res.returncode != 0:
        raise RuntimeError(f"Failed to create remote dirs: {res.stderr}")

    print(">>> 2. Linking base CNFs on omarchy...")
    cmd_link = (
        f"for f in {REMOTE_BASE_DIR}/Z2_c*.cnf; do "
        f"  ln -sf \"$f\" {REMOTE_WORK_DIR}/base/$(basename \"$f\"); "
        f"done; ls -1 {REMOTE_WORK_DIR}/base | wc -l"
    )
    res = run_ssh(cmd_link)
    print(f"    Linked {res.stdout.strip()} base CNF files in {REMOTE_WORK_DIR}/base/")

    print(">>> 3. Verifying remote binaries...")
    cmd_check_bin = f"{REMOTE_CADICAL} --version; {REMOTE_DRAT_TRIM} 2>&1 | head -n 1"
    res = run_ssh(cmd_check_bin)
    if res.returncode != 0 and "usage:" not in res.stdout:
        print(f"Warning: Binary verification output: {res.stdout}\n{res.stderr}", file=sys.stderr)
    else:
        print(f"    CaDiCaL & drat-trim operational on omarchy.")

    print(">>> 4. Uploading worker script...")
    worker_script_path = REPO_ROOT / "scratch" / "omarchy_worker.py"
    worker_script_path.parent.mkdir(parents=True, exist_ok=True)
    worker_script_path.write_text(generate_remote_worker_script(), encoding="utf-8")
    run_scp_upload(worker_script_path, f"{REMOTE_WORK_DIR}/omarchy_worker.py")
    run_ssh(f"chmod +x {REMOTE_WORK_DIR}/omarchy_worker.py")
    print("    Uploaded omarchy_worker.py.")

    print(">>> Setup complete.")


def prepare_tasks(
    subcases_filter: Optional[List[str]] = None,
    cubes_filter: Optional[List[int]] = None,
) -> List[Dict[str, Any]]:
    """Build list of task dictionaries for the selected cubes."""
    tasks: List[Dict[str, Any]] = []
    target_subcases = REMAINING_SUBCASE_TUPLES

    if subcases_filter:
        s_set = set(subcases_filter)
        target_subcases = [c for c in REMAINING_SUBCASE_TUPLES if subcase_name(c) in s_set]

    for c in target_subcases:
        info = compute_subcase_info(c)
        name = info["name"]
        cube_indices = range(len(info["cubes"]))
        if cubes_filter:
            cube_indices = [idx for idx in cube_indices if idx in cubes_filter]

        for idx in cube_indices:
            tasks.append({
                "tag": f"{name}_cube_{idx:02d}",
                "subcase": name,
                "cube_idx": idx,
                "cube_lits": info["cubes"][idx],
            })

    return tasks


def launch_run(
    subcases: Optional[List[str]] = None,
    cubes: Optional[List[int]] = None,
    workers: int = 16,
    timeout: int = 3600,
) -> None:
    """Prepare task manifest, upload to omarchy, and launch remote pool."""
    tasks = prepare_tasks(subcases, cubes)
    print(f"Prepared {len(tasks)} tasks.")

    tasks_file = REPO_ROOT / "scratch" / "tasks.json"
    tasks_file.parent.mkdir(parents=True, exist_ok=True)
    with open(tasks_file, "w") as f:
        json.dump(tasks, f)

    print("Uploading tasks.json to omarchy...")
    run_scp_upload(tasks_file, f"{REMOTE_WORK_DIR}/tasks.json")

    print(f"Launching remote worker pool ({workers} threads on omarchy)...")
    cmd_run = (
        f"cd {REMOTE_WORK_DIR} && "
        f"nohup nice -n 10 python3 omarchy_worker.py "
        f"--tasks-file {REMOTE_WORK_DIR}/tasks.json "
        f"--workers {workers} --timeout {timeout} "
        f"> {REMOTE_WORK_DIR}/worker.out 2>&1 & "
        f"echo $! > {REMOTE_WORK_DIR}/worker.pid && cat {REMOTE_WORK_DIR}/worker.pid"
    )
    res = run_ssh(cmd_run)
    pid = res.stdout.strip()
    print(f"Launched on omarchy with PID: {pid}")
    print(f"To monitor, run: python3 scripts/dispatch_z2_cubes_omarchy.py --status")


def check_status() -> None:
    """Inspect status of remote execution on omarchy."""
    print("=" * 80)
    print(f"OMARCHY REMOTE POOL STATUS ({REMOTE_HOST})")
    print("=" * 80)

    # 1. Check PID and running processes
    cmd_proc = (
        f"if [ -f {REMOTE_WORK_DIR}/worker.pid ]; then "
        f"  pid=$(cat {REMOTE_WORK_DIR}/worker.pid); "
        f"  if ps -p $pid > /dev/null 2>&1; then echo \"WORKER_ALIVE $pid\"; else echo \"WORKER_DEAD $pid\"; fi; "
        f"else echo \"NO_PID_FILE\"; fi; "
        f"ps aux | grep -E '[c]adical.*z2_cubes12/run/|[d]rat-trim.*z2_cubes12/run/' | wc -l"
    )
    res = run_ssh(cmd_proc)
    lines = res.stdout.strip().splitlines()
    worker_status = lines[0] if lines else "UNKNOWN"
    active_solver_procs = lines[1] if len(lines) > 1 else "0"

    print(f"Worker process status: {worker_status}")
    print(f"Active solver/checker processes: {active_solver_procs}")

    # 2. Read remote status JSON
    cmd_read_status = f"cat {REMOTE_WORK_DIR}/worker_status.json 2>/dev/null || true"
    res_status = run_ssh(cmd_read_status)
    if res_status.stdout.strip():
        try:
            st = json.loads(res_status.stdout.strip())
            total = st.get("total", 0)
            comp = st.get("completed", 0)
            rem = st.get("remaining", 0)
            elapsed = st.get("elapsed_s", 0)
            verified = st.get("verified_unsat", 0)

            print(f"Progress: {comp}/{total} completed ({rem} remaining)")
            print(f"Verified UNSAT: {verified}")
            print(f"Elapsed time: {elapsed:.1f}s")
        except Exception as e:
            print(f"Status file parse error: {e}")
    else:
        print("No worker_status.json found yet.")

    # 3. Read tail of progress.log
    cmd_tail = f"tail -n 10 {REMOTE_WORK_DIR}/progress.log 2>/dev/null || true"
    res_tail = run_ssh(cmd_tail)
    if res_tail.stdout.strip():
        print("\nRecent progress log entries:")
        for line in res_tail.stdout.strip().splitlines():
            print(f"  {line}")

    # 4. Check system load
    cmd_load = "uptime; free -h | grep Mem"
    res_load = run_ssh(cmd_load)
    if res_load.stdout.strip():
        print(f"\nSystem Load:\n  {res_load.stdout.strip()}")

    print("=" * 80)


def stop_remote() -> None:
    """Stop remote workers and child solvers on omarchy."""
    print("Stopping remote worker and solver processes on omarchy...")
    cmd_stop = (
        f"if [ -f {REMOTE_WORK_DIR}/worker.pid ]; then "
        f"  kill -9 $(cat {REMOTE_WORK_DIR}/worker.pid) 2>/dev/null || true; "
        f"  rm -f {REMOTE_WORK_DIR}/worker.pid; "
        f"fi; "
        f"pkill -f '[c]adical.*z2_cubes12/run/' || true; "
        f"pkill -f '[d]rat-trim.*z2_cubes12/run/' || true; "
        f"pkill -f '[o]marchy_worker.py' || true; "
        f"echo 'STOPPED'"
    )
    res = run_ssh(cmd_stop)
    print(f"Result: {res.stdout.strip()}")


def collect_results(local_dest: Path = DEFAULT_LOCAL_PROOF_DIR) -> None:
    """Collect proofs, logs, and status from omarchy."""
    local_dest.mkdir(parents=True, exist_ok=True)
    print(f"Collecting results from {REMOTE_HOST}:{REMOTE_WORK_DIR} -> {local_dest}...")

    cmd_rsync = [
        "rsync",
        "-avz",
        "--include=*/",
        "--include=*.drat",
        "--include=*.core.cnf",
        "--include=*.log",
        "--include=*.json",
        "--exclude=*.cnf",
        f"{REMOTE_HOST}:{REMOTE_WORK_DIR}/",
        str(local_dest),
    ]
    proc = subprocess.run(cmd_rsync, capture_output=True, text=True)
    print(proc.stdout)
    if proc.returncode != 0:
        print(f"Rsync warning/error: {proc.stderr}", file=sys.stderr)
    print("Collection completed.")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Remote Multi-Threaded SAT Dispatcher on omarchy"
    )
    parser.add_argument("--setup", action="store_true", help="Setup directories and scripts on omarchy")
    parser.add_argument("--run", action="store_true", help="Launch solving run on omarchy")
    parser.add_argument("--status", action="store_true", help="Check status of run on omarchy")
    parser.add_argument("--collect", action="store_true", help="Collect proofs and logs from omarchy")
    parser.add_argument("--stop", action="store_true", help="Stop remote processes on omarchy")

    parser.add_argument("--subcases", nargs="+", help="Filter specific subcases (e.g. Z2_c1_s3)")
    parser.add_argument("--cubes", type=int, nargs="+", help="Filter specific cubes (e.g. --cubes 37)")
    parser.add_argument("--workers", type=int, default=16, help="Worker threads (default: 16)")
    parser.add_argument("--timeout", type=int, default=3600, help="Timeout in seconds per cube (default: 3600)")
    parser.add_argument("--local-dest", type=Path, default=DEFAULT_LOCAL_PROOF_DIR, help="Local dest for --collect")

    args = parser.parse_args()

    if args.setup:
        setup_remote()
    elif args.run:
        launch_run(args.subcases, args.cubes, args.workers, args.timeout)
    elif args.status:
        check_status()
    elif args.collect:
        collect_results(args.local_dest)
    elif args.stop:
        stop_remote()
    else:
        parser.print_help()


if __name__ == "__main__":
    main()
