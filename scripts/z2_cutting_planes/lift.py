"""One-variable Balas lift-and-project on an optsys equality system.  EXPLORED.

For a split variable j the lifted point is x = x_j v + (1 - x_j) u, with y = x_j v,
A u = b, A v = b, and 0 <= u, v <= 1.  The LP is in the variables (x, y).

  python3 -I lift.py selftest
  python3 -I lift.py 181

A HiGHS status of 2 is numerical.  It is not a certificate.
"""
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib  # noqa: E402
import optsys as osy  # noqa: E402

OUT = os.path.join(lib.OUT, "lift")


def _most_fractional(x):
    best = None
    for j, v in enumerate(x):
        if v <= lib.TOL or v >= 1 - lib.TOL:
            continue
        gap = abs(float(v) - 0.5)
        if best is None or gap < best[0] or (gap == best[0] and j < best[1]):
            best = (gap, j, float(v))
    return best


def lift_lp(rows, j, tlim=600):
    """Return (status, seconds, nvars, result).  status is scipy's linprog code."""
    import numpy as np
    import scipy.sparse as sp
    from scipy.optimize import linprog

    A, b = osy.to_csr(rows)
    A = A.tocoo()
    m, n = A.shape
    # equalities
    r1 = np.concatenate([A.row, np.arange(m)])
    c1 = np.concatenate([A.col + n, np.full(m, j)])
    d1 = np.concatenate([A.data.astype(float), -b])
    rhs1 = np.zeros(m)
    r2 = np.concatenate([A.row, A.row, np.arange(m)])
    c2 = np.concatenate([A.col, A.col + n, np.full(m, j)])
    d2 = np.concatenate([A.data.astype(float), -A.data.astype(float), b])
    rhs2 = b.copy()
    r3 = np.array([2 * m, 2 * m])
    c3 = np.array([j, n + j])
    d3 = np.array([-1.0, 1.0])
    rhs3 = np.array([0.0])
    req = np.concatenate([r1, r2 + m, r3])
    ceq = np.concatenate([c1, c2, c3])
    deq = np.concatenate([d1, d2, d3])
    beq = np.concatenate([rhs1, rhs2, rhs3]).astype(float)
    A_eq = sp.csr_matrix((deq, (req, ceq)), shape=(2 * m + 1, 2 * n))

    # y_i <= x_j,  y_i <= x_i,  x_i - y_i + x_j <= 1
    ru, cu, du, bu = [], [], [], []
    for i in range(n):
        ru += [3 * i, 3 * i, 3 * i + 1, 3 * i + 1, 3 * i + 2, 3 * i + 2, 3 * i + 2]
        cu += [n + i, j, n + i, i, i, n + i, j]
        du += [1.0, -1.0, 1.0, -1.0, 1.0, -1.0, 1.0]
        bu += [0.0, 0.0, 1.0]
    A_ub = sp.csr_matrix((du, (ru, cu)), shape=(3 * n, 2 * n))
    b_ub = np.array(bu, dtype=float)
    t0 = time.time()
    res = linprog(np.zeros(2 * n), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=beq,
                  bounds=(0, 1), method="highs",
                  options={"time_limit": tlim, "presolve": True})
    return int(res.status), time.time() - t0, 2 * n, res


def selftest():
    rows = osy.Rows()
    rows.add_vars(1)
    r = rows.add("t", 1)
    rows.acc(r, 0, 2)
    st, dt, nv, _ = lift_lp(rows, 0, tlim=30)
    print(json.dumps({"case": "2x=1", "status": st, "s": round(dt, 3), "nvars": nv}))
    if st != 2:
        return 1
    rows2 = osy.Rows()
    rows2.add_vars(1)
    r = rows2.add("t", 1)
    rows2.acc(r, 0, 1)
    st, dt, nv, res = lift_lp(rows2, 0, tlim=30)
    print(json.dumps({"case": "x=1", "status": st, "s": round(dt, 3), "x": None if res.x is None else float(res.x[0])}))
    return 0 if st == 0 else 1


def one(idx):
    os.makedirs(OUT, exist_ok=True)
    rows, meta = lib.build_star(idx, "class")
    n = rows.nvar
    if 2 * n > 2e5:
        rec = {"class": idx, "verdict": "skipped, lifted size above 2e5", "nvars": 2 * n}
    else:
        st0, dt0, res0 = lib.lp_solve(rows, [], tlim=180)
        rec = {"class": idx, "f_e": meta["f_e"], "type0": meta["type0"],
               "base_vars": n, "lifted_vars": 2 * n, "lp_status": st0, "lp_s": round(dt0, 2)}
        if st0 != 0 or res0.x is None:
            rec["verdict"] = "no base LP vertex"
        else:
            pick = _most_fractional(res0.x)
            if pick is None:
                rec["verdict"] = "base LP is integral"
            else:
                _gap, j, val = pick
                st, dt, nv, res = lift_lp(rows, j, tlim=600)
                rec["split"] = {"j": j, "value": val}
                rec["lift"] = {"status": st, "s": round(dt, 2), "nvars": nv}
                if st == 0:
                    rec["verdict"] = "lifted LP feasible"
                elif st == 2:
                    rec["verdict"] = "lifted LP infeasible (numerical, no certificate)"
                elif st == 1:
                    rec["verdict"] = "lifted LP time limit"
                else:
                    rec["verdict"] = f"lifted LP status {st}"
    path = os.path.join(OUT, f"c{idx:03d}.json")
    with open(path, "w") as fh:
        json.dump(rec, fh)
    print(json.dumps(rec), flush=True)
    return rec


def main():
    if sys.argv[1] == "selftest":
        sys.exit(selftest())
    one(int(sys.argv[1]))


if __name__ == "__main__":
    main()
