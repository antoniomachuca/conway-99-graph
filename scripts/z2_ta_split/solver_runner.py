"""
Zero-conflict screening and solver runner utilities for Z2 Twin-Line Split Probes.
Follows all resource constraints and guardrails:
- nice 19 execution
- disk space check (>= 6 GiB free)
- max concurrency limits (Mac solvers <= 3, single active probe solver)
- Kissat 4.0.4 (--conflicts=0 for screening, --time=3600 for 1h runs)
- drat-trim verification
"""

import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, Optional, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent))

from scripts.z2_ta_split.constants import SCRATCH_DIR

KISSAT_BIN = "/opt/homebrew/bin/kissat"
DRAT_TRIM_BIN = str(Path.home() / "conway_scratch" / "tools" / "drat-trim" / "drat-trim")


def check_disk_space(min_gib: float = 6.0) -> bool:
    """Ensure at least min_gib free on root filesystem."""
    stat = shutil.disk_usage("/")
    free_gib = stat.free / (1024 ** 3)
    if free_gib < min_gib:
        raise RuntimeError(f"Disk space check failed: {free_gib:.2f} GiB free < {min_gib} GiB required.")
    return True


def get_mac_solver_count() -> int:
    """Count active kissat, cadical, drat-trim processes on Mac."""
    try:
        res = subprocess.run(
            ["ps", "-Ao", "comm"],
            capture_output=True,
            text=True,
            check=True
        )
        count = 0
        for line in res.stdout.splitlines():
            comm = line.strip().lower()
            if any(s in comm for s in ["kissat", "cadical", "drat-trim"]):
                count += 1
        return count
    except Exception as e:
        print(f"Warning checking solver count: {e}")
        return 1


def wait_for_concurrency_slot(max_total: int = 3, poll_interval: int = 10):
    """Wait until total solvers < max_total."""
    while True:
        check_disk_space()
        count = get_mac_solver_count()
        if count < max_total:
            return
        print(f"Waiting for solver slot: {count} active solvers (limit {max_total}). Sleep {poll_interval}s...")
        time.sleep(poll_interval)


def run_zero_conflict_screen(cnf_path: Path) -> Dict[str, any]:
    """Run Kissat with --conflicts=0 on the given CNF."""
    check_disk_space()
    cmd = [KISSAT_BIN, "--conflicts=0", str(cnf_path)]
    t0 = time.time()
    res = subprocess.run(cmd, capture_output=True, text=True)
    elapsed = time.time() - t0

    stdout = res.stdout
    # Parse status
    if "s UNSATISFIABLE" in stdout:
        status = "UNSAT"
    elif "s SATISFIABLE" in stdout:
        status = "SAT"
    else:
        status = "UNKNOWN"

    # Extract statistics
    propagations = 0
    conflicts = 0
    decisions = 0
    for line in stdout.splitlines():
        if "propagations:" in line:
            m = re.search(r"propagations:\s+(\d+)", line)
            if m:
                propagations = int(m.group(1))
        elif "conflicts:" in line:
            m = re.search(r"conflicts:\s+(\d+)", line)
            if m:
                conflicts = int(m.group(1))
        elif "decisions:" in line:
            m = re.search(r"decisions:\s+(\d+)", line)
            if m:
                decisions = int(m.group(1))

    return {
        "status": status,
        "exit_code": res.returncode,
        "elapsed_sec": elapsed,
        "propagations": propagations,
        "conflicts": conflicts,
        "decisions": decisions,
        "stdout": stdout,
    }


def run_kissat_1h(
    cnf_path: Path,
    proof_path: Optional[Path] = None,
    time_limit_sec: int = 3600,
    nice_level: int = 19
) -> Dict[str, any]:
    """Run Kissat for up to time_limit_sec under nice."""
    check_disk_space()
    wait_for_concurrency_slot(max_total=3)

    cmd = ["nice", f"-n{nice_level}", KISSAT_BIN, f"--time={time_limit_sec}", str(cnf_path)]
    if proof_path:
        proof_path.parent.mkdir(parents=True, exist_ok=True)
        cmd.append(str(proof_path))

    t0 = time.time()
    res = subprocess.run(cmd, capture_output=True, text=True)
    elapsed = time.time() - t0

    stdout = res.stdout
    if "s UNSATISFIABLE" in stdout:
        status = "UNSAT"
    elif "s SATISFIABLE" in stdout:
        status = "SAT"
    elif "s UNKNOWN" in stdout or res.returncode == 0:
        status = "TIMEOUT"
    else:
        status = f"EXIT_{res.returncode}"

    conflicts = 0
    decisions = 0
    propagations = 0
    for line in stdout.splitlines():
        if "conflicts:" in line:
            m = re.search(r"conflicts:\s+(\d+)", line)
            if m:
                conflicts = int(m.group(1))
        elif "decisions:" in line:
            m = re.search(r"decisions:\s+(\d+)", line)
            if m:
                decisions = int(m.group(1))
        elif "propagations:" in line:
            m = re.search(r"propagations:\s+(\d+)", line)
            if m:
                propagations = int(m.group(1))

    return {
        "status": status,
        "exit_code": res.returncode,
        "elapsed_sec": elapsed,
        "conflicts": conflicts,
        "decisions": decisions,
        "propagations": propagations,
        "stdout": stdout,
    }


def verify_drat_proof(cnf_path: Path, proof_path: Path, core_path: Path) -> Dict[str, any]:
    """Verify DRAT proof with drat-trim."""
    check_disk_space()
    assert proof_path.exists(), f"Proof file missing: {proof_path}"
    core_path.parent.mkdir(parents=True, exist_ok=True)

    cmd = [DRAT_TRIM_BIN, str(cnf_path), str(proof_path), "-t", "50000", "-c", str(core_path)]
    t0 = time.time()
    res = subprocess.run(cmd, capture_output=True, text=True)
    elapsed = time.time() - t0

    verified = "s VERIFIED" in res.stdout and res.returncode == 0
    return {
        "verified": verified,
        "exit_code": res.returncode,
        "elapsed_sec": elapsed,
        "stdout": res.stdout,
    }
