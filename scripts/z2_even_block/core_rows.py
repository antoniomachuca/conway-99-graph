"""Read a drat-trim core of a local_cnf.py system as rows, and shrink it.  EXPLORED tool.

  python3 -I core_rows.py STEM                 rows (tags) met by STEM.core.cnf, by family
  python3 -I core_rows.py STEM shrink [SECS]   deletion pass over those rows with Kissat

A row is one tag of local_cnf.py ("PT z v", "LM v w", "G3 ij v", "K i-j", ...); its auxiliary
AND and counter clauses carry the same tag, so deleting a row deletes its definitions too.
shrink starts from the rows met by the core, drops one row at a time, and keeps the drop
whenever Kissat still answers s UNSATISFIABLE within SECS (default 60) seconds.  The final row
set is written to STEM.min.cnf and STEM.min.rows; it is UNSAT by Kissat only (no DRAT here;
run run_sat.py on STEM.min.cnf for a checked verdict).
"""
import collections
import json
import os
import subprocess
import sys

KISSAT = "/opt/homebrew/bin/kissat"


def load(stem):
    T = json.load(open(stem + ".tags.json"))
    cls = []
    with open(stem + ".cnf") as fh:
        for line in fh:
            if line[0] in "cp":
                continue
            cls.append(tuple(int(x) for x in line.split()[:-1]))
    return T, cls


def core_rows(stem, T, cls):
    by = collections.defaultdict(set)
    for c, t in zip(cls, T["ctag"]):
        by[tuple(sorted(c))].add(t)
    rows = set()
    n = 0
    with open(stem + ".core.cnf") as fh:
        for line in fh:
            if line[0] in "cp":
                continue
            c = tuple(sorted(int(x) for x in line.split()[:-1]))
            rows |= by[c]
            n += 1
    return n, rows


def describe(T, rows):
    fam = collections.Counter(T["tags"][r].split()[0] for r in rows)
    return dict(sorted(fam.items()))


def write_sub(path, nv, cls, ctag, keep):
    sub = [c for c, t in zip(cls, ctag) if t in keep]
    with open(path, "w") as fh:
        fh.write(f"p cnf {nv} {len(sub)}\n")
        for c in sub:
            fh.write(" ".join(map(str, c)) + " 0\n")


def unsat(path, secs):
    r = subprocess.run(["/usr/bin/nice", "-n", "10", KISSAT, "-q", f"--time={secs}", "-n", path],
                       capture_output=True, text=True)
    return r.returncode == 20


def main():
    stem = sys.argv[1]
    T, cls = load(stem)
    nv = json.load(open(stem + ".tags.json"))["meta"]["nvars"]
    n, rows = core_rows(stem, T, cls)
    print(json.dumps({"core_clauses": n, "rows": len(rows), "families": describe(T, rows)}))
    if len(sys.argv) < 3 or sys.argv[2] != "shrink":
        for r in sorted(rows, key=lambda r: T["tags"][r]):
            print(T["tags"][r])
        return
    secs = int(sys.argv[3]) if len(sys.argv) > 3 else 60
    keep = set(rows)
    tmp = stem + ".try.cnf"
    write_sub(tmp, nv, cls, T["ctag"], keep)
    if not unsat(tmp, secs):
        print("core rows alone are not UNSAT within the limit; stop")
        return
    order = sorted(rows, key=lambda r: (T["tags"][r].split()[0] in ("K",), T["tags"][r]))
    for r in order:
        trial = keep - {r}
        write_sub(tmp, nv, cls, T["ctag"], trial)
        if unsat(tmp, secs):
            keep = trial
    os.remove(tmp)
    write_sub(stem + ".min.cnf", nv, cls, T["ctag"], keep)
    with open(stem + ".min.rows", "w") as fh:
        for r in sorted(keep, key=lambda r: T["tags"][r]):
            fh.write(T["tags"][r] + "\n")
    print(json.dumps({"min_rows": len(keep), "families": describe(T, keep)}))


if __name__ == "__main__":
    main()
