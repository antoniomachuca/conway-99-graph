"""Recompute a claimed parity certificate from optsys rows.  EXPLORED check (prompt 36).

  python3 -I verify_cert.py k3 IDX CERT.json
  python3 -I verify_cert.py class IDX CERT.json

CERT.json is a list of row indices.  The check sums those rows over Z.  It accepts the
certificate only when every coefficient is even and the right-hand side is odd.
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib  # noqa: E402


def main():
    kind, idx, path = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    indices = json.load(open(path))
    rows, meta = lib.build_star(idx, kind)
    acc = {}
    rhs = 0
    for i in indices:
        rhs += int(rows.rhs[i])
        for c, v in zip(rows.cols[i], rows.vals[i]):
            acc[c] = acc.get(c, 0) + int(v)
    odd = [c for c, v in acc.items() if v % 2]
    ok = (rhs % 2 == 1) and not odd
    print(json.dumps({
        "verified": ok,
        "kind": kind,
        "class": idx,
        "vars": meta["vars"],
        "rows_in_certificate": len(indices),
        "rhs": rhs,
        "odd_coefficients": len(odd),
        "max_abs": max((abs(v) for v in acc.values()), default=0),
    }))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
