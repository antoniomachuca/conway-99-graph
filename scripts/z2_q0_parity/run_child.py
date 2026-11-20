"""Bounded child runner for the q0 parity search.

Starts one child in its own process group, under `nice 19`, and kills that
process group only when the wall-clock budget expires.  Default budget 280 s,
never more than 280 s.  Usage:

    python3 -I scripts/z2_q0_parity/run_child.py [SECONDS] -- cmd [args...]

Exit code is the child's, or 124 on a group kill.  Nothing here signals a
process it did not start.
"""
import os
import signal
import subprocess
import sys
import time

CAP = 280


def main() -> int:
    argv = sys.argv[1:]
    budget = float(CAP)
    if argv and argv[0] != "--":
        budget = float(argv[0])
        argv = argv[1:]
    if argv and argv[0] == "--":
        argv = argv[1:]
    if not argv:
        print("usage: run_child.py [SECONDS] -- cmd [args...]", file=sys.stderr)
        return 2
    budget = min(budget, float(CAP))
    t0 = time.time()
    child = subprocess.Popen(
        ["/usr/bin/nice", "-n", "19"] + argv,
        start_new_session=True,
        stdout=sys.stdout,
        stderr=sys.stderr,
    )
    while True:
        try:
            rc = child.wait(timeout=1.0)
            print(f"[run_child] exit {rc} after {time.time() - t0:.1f}s")
            return rc
        except subprocess.TimeoutExpired:
            pass
        if time.time() - t0 >= budget:
            pgid = os.getpgid(child.pid)
            print(f"[run_child] budget {budget:.0f}s reached; killing process group {pgid}",
                  file=sys.stderr)
            try:
                os.killpg(pgid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            try:
                child.wait(timeout=10)
            except subprocess.TimeoutExpired:
                pass
            print(f"[run_child] killed after {time.time() - t0:.1f}s")
            return 124


if __name__ == "__main__":
    sys.exit(main())
