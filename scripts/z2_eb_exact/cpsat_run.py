"""M2: CP-SAT on an OPB of equalities (prompt 44 §5.1).  EXPLORED tool.

  ~/conway_scratch/venv_cpsat/bin/python -I -B cpsat_run.py IN.opb OUT_PREFIX [TIME] [WORKERS] [SEED]

One Boolean per variable, one linear equality per row.  Defaults: 1800 s, 6 workers, seed 1.
Writes OUT_PREFIX.json (status, seconds, parameters, rowcheck result) and, if a point is found,
OUT_PREFIX.point (one 0/1 value per line, x1 first), checked by rowcheck.violated.
"""
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from opb_cnf import read_opb  # noqa: E402
from rowcheck import violated  # noqa: E402
import ortools  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


def main():
    opb, out = sys.argv[1], sys.argv[2]
    tlim = float(sys.argv[3]) if len(sys.argv) > 3 else 1800.0
    workers = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    nvars, rows = read_opb(opb)
    m = cp_model.CpModel()
    x = [None] + [m.NewBoolVar(f"x{i}") for i in range(1, nvars + 1)]
    for terms, rhs in rows:
        m.Add(sum(c * x[v] for c, v in terms) == rhs)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = tlim
    s.parameters.num_workers = workers
    s.parameters.random_seed = seed
    t0 = time.time()
    st = s.Solve(m)
    dt = time.time() - t0
    res = {"opb": os.path.abspath(opb), "status": s.StatusName(st), "seconds": round(dt, 1),
           "wall_time": s.WallTime(), "conflicts": s.NumConflicts(), "branches": s.NumBranches(),
           "max_time_in_seconds": tlim, "num_workers": workers, "random_seed": seed,
           "ortools": ortools.__version__, "nvars": nvars, "rows": len(rows)}
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        pt = [0] + [int(s.Value(x[i])) for i in range(1, nvars + 1)]
        with open(out + ".point", "w") as fh:
            fh.write("".join(f"{v}\n" for v in pt[1:]))
        bad = violated(rows, pt)
        res["rowcheck_violated"] = len(bad)
        res["point"] = out + ".point"
    with open(out + ".json", "w") as fh:
        json.dump(res, fh, indent=1)
    print(json.dumps(res))


if __name__ == "__main__":
    main()
