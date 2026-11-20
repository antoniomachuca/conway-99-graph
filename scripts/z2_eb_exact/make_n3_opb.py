"""Write T2 case 0 (note 55 §4) as OPB: rows of rebuild_closed_star_case(0, seed=9).  EXPLORED tool.

  python3 -I -B make_n3_opb.py OUT.opb
Also writes OUT.labels.json (row labels as in encode_rows_to_cnf).
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "z2_c3b"))
sys.path.insert(0, os.path.join(HERE, "..", "z2_cutting_planes"))
import two_anchor_cnf as tac  # noqa: E402
import lib  # noqa: E402

rows, stars, info = tac.rebuild_closed_star_case(0, seed=9)
out = sys.argv[1]
# raw-order check: are cols already sorted, unique, nonzero (so aggregation keeps term order)?
raw_ok = all(list(c) == sorted(set(c)) and all(v != 0 for v in vs)
             for c, vs in zip(rows.cols, rows.vals))
lib.write_opb(rows, out)
ok, minfo = lib.opb_matches(rows, out)
labels = [f"{rows.fam[r]} {rows.note[r] if r < len(rows.note) else ''}".strip()
          for r in range(len(rows.fam))]
json.dump(labels, open(out + ".labels.json", "w"))
print({"nvar": rows.nvar, "rows": len(rows.fam), "raw_sorted_unique": raw_ok,
       "opb_match": ok, "minfo": minfo, "steps": info.get("steps")})
