"""Keep only the rows of a local_cnf.py system whose tag matches one of the given patterns.

  python3 -I subsys.py STEM OUT_STEM REGEX [REGEX ...]

A row is a tag; all its clauses (with its AND and counter definitions) are kept or dropped
together, so OUT_STEM.cnf is a sub-system: if it is UNSAT, so is STEM.cnf.  Writes
OUT_STEM.cnf and OUT_STEM.tags.json in the format of local_cnf.py.  EXPLORED tool.
"""
import json
import re
import sys


def main():
    stem, out, pats = sys.argv[1], sys.argv[2], [re.compile(p) for p in sys.argv[3:]]
    T = json.load(open(stem + ".tags.json"))
    keep_tag = [any(p.fullmatch(t) for p in pats) for t in T["tags"]]
    nv = T["meta"]["nvars"]
    cls, ctag = [], []
    with open(stem + ".cnf") as fh:
        rows = (l for l in fh if l[0] not in "cp")
        for line, t in zip(rows, T["ctag"]):
            if keep_tag[t]:
                cls.append(line)
                ctag.append(t)
    meta = dict(T["meta"], parent=stem.split("/")[-1], patterns=sys.argv[3:], nclauses=len(cls),
                rows=sum(1 for t in set(ctag)))
    with open(out + ".cnf", "w") as fh:
        fh.write(f"c {json.dumps(meta)}\n")
        fh.write(f"p cnf {nv} {len(cls)}\n")
        fh.writelines(cls)
    with open(out + ".tags.json", "w") as fh:
        json.dump({"meta": meta, "nx": T["nx"], "tags": T["tags"], "ctag": ctag}, fh)
    print(json.dumps(meta))


if __name__ == "__main__":
    main()
