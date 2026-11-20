"""Encoder self-test (prompt 44 §5.1).  EXPLORED tool.

  python3 -I -B selftest.py OPB CNF MODE N SEED OUT.jsonl [POINT] [JOBS]

MODE: point (the POINT file itself), mutate (N one-orbit mutations of POINT), random (N
assignments with one option per orbit).  Each assignment is judged twice:
  rowcheck: no OPB row violated;
  kissat:   CNF plus one unit per original variable is SAT (rc 10) or UNSAT (rc 20).
A disagreement is accept != (rc == 10); any other rc is 'undecided'.
Orbits are read off the OPB: the leading rows with all coefficients +1 and rhs 1, which must
partition the variables.
"""
import json
import os
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from opb_cnf import read_opb  # noqa: E402
from rowcheck import violated  # noqa: E402

KISSAT = "/opt/homebrew/bin/kissat"


def orbits(nvars, rows):
    orb, got = [], set()
    for terms, rhs in rows:
        if len(got) == nvars or rhs != 1 or any(c != 1 for c, _ in terms):
            break
        orb.append([v for _, v in terms])
        got.update(orb[-1])
    seen = [v for o in orb for v in o]
    assert len(seen) == len(set(seen)) == nvars, (len(orb), len(seen), nvars)
    return orb


def kissat_rc(header_counts, body, nvo, x):
    ntot, ncl = header_counts
    units = "".join(f"{v if x[v] else -v} 0\n" for v in range(1, nvo + 1)).encode()
    head = f"p cnf {ntot} {ncl + nvo}\n".encode()
    p = subprocess.run(["nice", "-n", "10", KISSAT, "-q", "-n", "--time=300"],
                       input=head + body + units, capture_output=True)
    return p.returncode


def main():
    opb, cnf, mode, n, seed, out = sys.argv[1:7]
    point = sys.argv[7] if len(sys.argv) > 7 and sys.argv[7] != "-" else None
    jobs = int(sys.argv[8]) if len(sys.argv) > 8 else 3
    n, rng = int(n), random.Random(int(seed))
    nvars, rows = read_opb(opb)
    if os.path.exists(opb + ".labels.json"):  # multi-anchor OPB: orbit rows by label
        labels = json.load(open(opb + ".labels.json"))
        orb = [[v for _, v in rows[r][0]] for r, t in enumerate(labels)
               if t.split()[0].endswith("orbit")]
        assert sorted(v for o in orb for v in o) == list(range(1, nvars + 1))
    else:
        orb = orbits(nvars, rows)
    with open(cnf, "rb") as fh:
        first = fh.readline().split()
        body = fh.read()
    counts = (int(first[2]), int(first[3]))
    base = None
    if point:
        base = [0] + [int(t) for t in open(point).read().split()]
        assert len(base) == nvars + 1
    tests = []
    if mode == "point":
        tests.append(("point", base))
    elif mode == "mutate":
        for _ in range(n):
            o = rng.randrange(len(orb))
            on = [v for v in orb[o] if base[v]]
            assert len(on) == 1
            new = rng.choice([v for v in orb[o] if v != on[0]])
            x = list(base)
            x[on[0]], x[new] = 0, 1
            tests.append((f"mut o{o} {on[0]}->{new}", x))
    elif mode == "random":
        for _ in range(n):
            x = [0] * (nvars + 1)
            for o in orb:
                x[rng.choice(o)] = 1
            tests.append(("random", x))
    else:
        raise ValueError(mode)

    def one(t):
        tag, x = t
        bad = violated(rows, x)
        rc = kissat_rc(counts, body, nvars, x)
        acc = not bad
        verdict = "agree" if rc in (10, 20) and acc == (rc == 10) else (
            "undecided" if rc not in (10, 20) else "DISAGREE")
        return {"tag": tag, "violated": len(bad), "kissat_rc": rc, "verdict": verdict}

    tally = {"agree": 0, "DISAGREE": 0, "undecided": 0, "accepted": 0}
    with ThreadPoolExecutor(jobs) as ex, open(out, "a") as fh:
        for r in ex.map(one, tests):
            fh.write(json.dumps(r) + "\n")
            tally[r["verdict"]] += 1
            tally["accepted"] += r["violated"] == 0
    print(json.dumps({"opb": opb, "cnf": cnf, "mode": mode, "n": len(tests), "seed": seed,
                      "orbits": len(orb), **tally}))
    return 0 if tally["DISAGREE"] == 0 and tally["undecided"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
