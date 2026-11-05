"""Map a drat-trim core to OPB rows through an opb_cnf(.py|_ov.py) map (prompt 44).  EXPLORED tool.

  python3 -I -B core_rows.py CNF CORE LABELS.json OUT.json
A core clause is keyed by its sorted literals; it belongs to every row whose clause range holds an
equal clause.  Prints per-family: rows, rows with >= 1 core clause, core clauses, clauses.
"""
import json
import sys
from collections import defaultdict


def clauses(path):
    with open(path) as fh:
        for ln in fh:
            if ln[0] in "pc":
                continue
            yield tuple(sorted(int(t) for t in ln.split()[:-1]))


cnf, core, labp, out = sys.argv[1:5]
mp = json.load(open(cnf + ".map.json"))
labels = json.load(open(labp))
owner, row_of = defaultdict(list), []
for r, (lo, hi, _, _) in enumerate(mp["rows"]):
    row_of += [r] * (hi - lo)
for i, cl in enumerate(clauses(cnf)):
    owner[cl].append(row_of[i])
hit, n, unmatched = defaultdict(int), 0, 0
for cl in clauses(core):
    n += 1
    rs = set(owner.get(cl, []))
    unmatched += not rs
    for r in rs:
        hit[r] += 1
fam = defaultdict(lambda: [0, 0, 0, 0])
for r, (lo, hi, _, _) in enumerate(mp["rows"]):
    f = fam[labels[r].split()[0]]
    f[0] += 1; f[1] += hit[r] > 0; f[2] += hit[r]; f[3] += hi - lo
res = {"cnf": cnf, "core": core, "core_clauses": n, "unmatched": unmatched,
       "rows_in_core": sum(1 for r in hit if hit[r]), "rows": len(mp["rows"]),
       "families": dict(fam), "rows_not_in_core": [r for r in range(len(mp["rows"])) if not hit[r]]}
json.dump(res, open(out, "w"))
print({k: v for k, v in res.items() if k not in ("families", "rows_not_in_core")})
for k, v in fam.items():
    print(f"  {k:14s} rows {v[0]:4d} in_core {v[1]:4d} core_cl {v[2]:7d} cl {v[3]:7d}")
