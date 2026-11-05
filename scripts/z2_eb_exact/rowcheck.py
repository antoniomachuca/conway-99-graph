"""Check a 0/1 assignment against an OPB of equalities (prompt 44 §5.1).  EXPLORED tool.

  python3 -I -B rowcheck.py IN.opb POINT

POINT: one 0/1 value per line (x1 first), or a solver line "v 1 -2 3 ..." file.
Prints the number of violated rows and the first ones; exit code 0 iff none is violated.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from opb_cnf import read_opb  # noqa: E402


def read_point(path, nvars):
    lines = open(path).read().splitlines()
    if any(ln.startswith(("v ", "s ", "c ")) for ln in lines[:50]):
        x, seen = [0] * (nvars + 1), set()
        for ln in lines:
            if ln.startswith("v "):
                for t in ln.split()[1:]:
                    n = int(t)
                    if 0 < abs(n) <= nvars:
                        x[abs(n)] = 1 if n > 0 else 0
                        seen.add(abs(n))
        assert len(seen) == nvars, (len(seen), nvars)
        return x
    vals = [int(t) for t in " ".join(lines).split()]
    assert len(vals) == nvars and set(vals) <= {0, 1}, (len(vals), nvars)
    return [0] + vals


def violated(rows, x):
    bad = []
    for i, (terms, rhs) in enumerate(rows):
        s = sum(c * x[v] for c, v in terms)
        if s != rhs:
            bad.append((i, s, rhs))
    return bad


if __name__ == "__main__":
    nvars, rows = read_opb(sys.argv[1])
    x = read_point(sys.argv[2], nvars)
    bad = violated(rows, x)
    print(f"rows {len(rows)} vars {nvars} violated {len(bad)}")
    for i, s, rhs in bad[:20]:
        print(f"  row {i}: lhs {s} rhs {rhs}")
    sys.exit(0 if not bad else 1)
