"""One command, nice 10, killed at SECONDS or at 8 GiB.  EXPLORED wrapper (prompt 36).

  python3 -I bounded.py SECONDS LOG -- cmd [args...]

Same limits as scripts/z2_even_block/bounded.py.  The child is a process group this
wrapper started.  A status line is appended to LOG.
"""
import os
import signal
import subprocess
import sys
import time

EB = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "z2_even_block"))
sys.path.insert(0, EB)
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
    line = (f"[bounded] exit {p.returncode} wall {time.time() - t0:.1f}s "
            f"peak {peak // 1024}MB killed {killed}\n")
    with open(log, "a") as fh:
        fh.write(line)
    print(line, end="")
    return 124 if killed else p.returncode


if __name__ == "__main__":
    sys.exit(main())
