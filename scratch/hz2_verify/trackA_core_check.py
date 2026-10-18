"""Track F: check the six drat-trim cores of proofs/z2_cases against fresh Lean exports.

For each core: every clause must occur (as a literal set) in the Lean-exported CNF, and the
core itself must be unsatisfiable (checked by a small DPLL with unit propagation written
here). A subset of the clauses that is UNSAT makes the whole CNF UNSAT, independently of the
DRAT proof. Usage: check.py CNF_DIR CORE_DIR
"""
import sys
from pathlib import Path

NAMES = ["Z2_c2_s0", "Z2_c2_s1", "Z2_c1_s0", "Z2_c1_s2", "Z2_c0_s0", "Z2_c0_s44"]


def clauses(path):
    out, cur = [], []
    with open(path) as f:
        for line in f:
            if line.startswith(("p", "c")) or not line.strip():
                continue
            for t in line.split():
                v = int(t)
                if v == 0:
                    out.append(frozenset(cur)); cur = []
                else:
                    cur.append(v)
    assert not cur
    return out


def sat(cls, assign=None):
    assign = dict(assign or {})
    while True:
        unit, rest = None, []
        for c in cls:
            if any(assign.get(abs(l)) == (l > 0) for l in c):
                continue
            free = [l for l in c if abs(l) not in assign]
            if not free:
                return False
            if len(free) == 1:
                unit = free[0]; break
            rest.append(free)
        if unit is None:
            break
        assign[abs(unit)] = unit > 0
    if not rest:
        return True
    v = abs(rest[0][0])
    return sat(cls, {**assign, v: True}) or sat(cls, {**assign, v: False})


def main(cnf_dir, core_dir):
    bad = 0
    for n in NAMES:
        full = set(clauses(Path(cnf_dir) / f"{n}.cnf"))
        core = clauses(Path(core_dir) / f"{n}.core.cnf")
        sub = all(c in full for c in core)
        unsat = not sat(core)
        print(f"{n}: core clauses {len(core)}, all in Lean export: {sub}, core UNSAT: {unsat}")
        bad += (not sub) + (not unsat)
    print("failures:", bad)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:3]))
