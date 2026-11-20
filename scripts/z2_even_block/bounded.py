"""Run one command within the limits of prompt 31b section 1.2.  EXPLORED tool.

  caffeinate -i python3 -I bounded.py SECONDS LOG -- cmd [args...]

The command runs as `nice -n 10 cmd ...` in its own process group, with stdout and stderr in
LOG.  The group is killed after SECONDS of wall time or above 8 GiB resident.  One status line
(exit code, wall time, peak resident memory, kill reason) is appended to LOG.
"""
import os
import signal
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from intstep_batch import CAP_KB, group_rss_kb  # noqa: E402


def main():
    cap, log = float(sys.argv[1]), sys.argv[2]
    assert sys.argv[3] == "--"
    cmd = sys.argv[4:]
    t0 = time.time()
    peak = 0
    killed = None
    with open(log, "w") as fh:
        p = subprocess.Popen(["/usr/bin/nice", "-n", "10"] + cmd, stdout=fh,
                             stderr=subprocess.STDOUT, start_new_session=True)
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
    line = (f"[bounded] rc {p.returncode} wall {time.time() - t0:.1f}s "
            f"peak_rss {peak // 1024} MB killed {killed}")
    with open(log, "a") as fh:
        fh.write(line + "\n")
    print(line, flush=True)


if __name__ == "__main__":
    main()
