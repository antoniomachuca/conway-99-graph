"""The integer step of note 22 (prompt 31b section 1).  EXPLORED tool.

  python3 -I intstep.py class CLASSES.json IDX ANCHORS TLIM [STAR2.json] OUT.json
  python3 -I intstep.py k3 CLASSES.json IDX TLIM OUT.json

`class`: K = {01} at m = 7.  The star at the anchor e = 0 is class IDX of CLASSES.json
(star_classes.py 5 1), twin on edge 1 for mu and nu.  ANCHORS = 0 (one anchor) or 0,1 (also the
anchor f = 1, whose star is read from STAR2.json: {"mu": [...], "nu": [...]} on the local
points of T = edges 2..6, the same convention; optional "kedges" and "free" give the K-edges at
f and its free edges, default [0] and T, so subcase (ii) of note 37 is kedges [0, g]).  No pins:
the stars at the other points are not fixed, so the option sets are the full sets allowed by G1
and G3 (S1).  TLIM = 0 stops after GF(2) and the LP (LP limit 600 s).
`k3`: the negative control, K = {01, 02, 03} at anchor 0 (star_classes.py 3 0), T = edges 4..6.

Pipeline: GF(2) elimination -> LP relaxation (HiGHS; Farkas certificate if infeasible) ->
0-1 MILP (HiGHS, time limit TLIM) -> if feasible, the A_W stage at anchor 0 (aw.py).
Writes one JSON record to OUT.json.  MILP_DISP=1 prints the HiGHS log of the MILP to stdout.
"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import optsys as osy  # noqa: E402


def global_star(loc_mu, loc_nu, kedges, free, m=7):
    """Star on the points off the anchor edge: twin on the K-edges, the class on the free edges."""
    gp = lambda x: 2 * free[x // 2] + (x & 1)
    mu, nu = {}, {}
    for s in kedges:
        mu[2 * s], mu[2 * s + 1] = 2 * s + 1, 2 * s
        nu[2 * s], nu[2 * s + 1] = 2 * s + 1, 2 * s
    for x in range(2 * len(free)):
        mu[gp(x)] = gp(loc_mu[x])
        nu[gp(x)] = gp(loc_nu[x])
    return mu, nu


def block_type(mu, nu, free):
    """A (mu twin only), B (nu twin only), Z (neither) on each free edge."""
    out = []
    for s in free:
        a, b = mu[2 * s] == 2 * s + 1, nu[2 * s] == 2 * s + 1
        out.append("A" if a and not b else "B" if b and not a else "Z" if not (a or b) else "K")
    return "".join(out)


def lp_stage(rows, tlim):
    from scipy.optimize import linprog
    A, b = osy.to_csr(rows)
    t0 = time.time()
    res = linprog(np.zeros(rows.nvar), A_eq=A, b_eq=b, bounds=(0, 1), method="highs",
                  options={"time_limit": tlim, "presolve": True})
    return res.status, time.time() - t0, res


def farkas(rows, tlim):
    """min |y|_1 s.t. A^T y >= 0, b^T y = -1 (x >= 0 suffices: x <= 1 follows from orbit rows)."""
    from scipy.optimize import linprog
    import scipy.sparse as sp
    A, b = osy.to_csr(rows)
    m, n = A.shape
    AT = A.T.tocsr()
    Aub = sp.hstack([-AT, AT]).tocsr()
    Aeq = sp.csr_matrix(np.concatenate([b, -b]).reshape(1, -1))
    res = linprog(np.ones(2 * m), A_ub=Aub, b_ub=np.zeros(n), A_eq=Aeq, b_eq=[-1.0],
                  bounds=(0, None), method="highs", options={"time_limit": tlim})
    if res.x is None:
        return {"status": int(res.status)}
    y = res.x[:m] - res.x[m:]
    nz = np.flatnonzero(np.abs(y) > 1e-9)
    scale = 1 / min(abs(y[i]) for i in nz)
    fam = {}
    for i in nz:
        f = rows.fam[i].split(".")[-1]
        fam[f] = fam.get(f, 0) + 1
    return {"status": int(res.status), "rows": int(len(nz)), "families": fam,
            "cert": [(rows.note[i], round(float(y[i] * scale), 4), rows.rhs[i]) for i in nz][:200]}


def milp_stage(rows, tlim, disp=False):
    from scipy.optimize import milp, LinearConstraint, Bounds
    A, b = osy.to_csr(rows)
    t0 = time.time()
    res = milp(np.zeros(rows.nvar), constraints=[LinearConstraint(A, b, b)],
               integrality=np.ones(rows.nvar), bounds=Bounds(0, 1),
               options={"time_limit": tlim, "presolve": True, "disp": disp})
    return res, time.time() - t0


def run_pipeline(rec, anchors, tlim, aw_tlim, aw_rounds):
    import aw
    t0 = time.time()
    rows, bases, nl = osy.build(7, 14, anchors)
    rec["build_s"] = round(time.time() - t0, 1)
    rec["vars"] = rows.nvar
    rec["rows"] = len(rows.fam)
    rec["links"] = nl
    rec["options"] = [len(an.opts) for an in anchors]
    rec["empty_orbits"] = [an.empty for an in anchors]
    if any(an.empty for an in anchors):
        rec["verdict"] = "infeasible (an orbit has no option)"
        return rec
    t1 = time.time()
    v, rank, cert = osy.gf2_eliminate(rows)
    rec["gf2"] = {"verdict": v, "rank": rank, "s": round(time.time() - t1, 1)}
    if cert:
        rec["gf2"]["cert"] = osy.cert_summary(rows, cert)
        rec["verdict"] = "infeasible (GF(2))"
        return rec
    lp_tlim = min(tlim, 600) if tlim > 0 else 600
    st, dt, _ = lp_stage(rows, lp_tlim)
    rec["lp"] = {"status": int(st), "s": round(dt, 1)}
    if st == 2:
        rec["farkas"] = farkas(rows, lp_tlim)
        rec["verdict"] = "infeasible (LP)"
        return rec
    if st != 0:
        rec["verdict"] = "LP undecided"
        return rec
    if tlim <= 0:
        rec["verdict"] = "LP feasible (MILP not run)"
        return rec
    res, dt = milp_stage(rows, tlim, disp=os.environ.get("MILP_DISP") == "1")
    rec["milp"] = {"status": int(res.status), "message": res.message, "s": round(dt, 1)}
    if res.status == 2:
        rec["verdict"] = "infeasible (MILP)"
        return rec
    if res.x is None:
        rec["verdict"] = "MILP time limit"
        return rec
    x = np.round(res.x).astype(int)
    bad = osy.check_point(rows, x)
    rec["milp"]["violated_rows_of_rounded_point"] = len(bad)
    an0 = anchors[0]
    sol = [an0.opts[j] for j in np.flatnonzero(x[bases[0]:bases[0] + len(an0.opts)] == 1)]
    rec["solution_anchor0"] = [[o[0], osy.bits(o[3]), osy.bits(o[4])] for o in sol]
    rec["verdict"] = "one-point feasible"
    rec["aw"] = aw.aw_stage(7, 14, an0, sol, aw_tlim, aw_rounds)
    return rec


def main():
    mode = sys.argv[1]
    out = sys.argv[-1]
    if mode == "class":
        path, idx, aspec, tlim = sys.argv[2], int(sys.argv[3]), sys.argv[4], float(sys.argv[5])
        cls = json.load(open(path))["classes"][idx]
        free = [2, 3, 4, 5, 6]
        mu0, nu0 = global_star(cls["mu"], cls["nu"], [1], free)
        rec = {"mode": mode, "class": idx, "orbit": cls["orbit"], "anchors": aspec,
               "type0": block_type(mu0, nu0, free), "tlim": tlim}
        anchors = [osy.Anchor(7, 0, mu0, nu0, (1,), True)]
        if aspec == "0,1":
            s2 = json.load(open(sys.argv[6]))
            kedges2, free2 = s2.get("kedges", [0]), s2.get("free", free)
            mu2l, nu2l = global_star(s2["mu"], s2["nu"], kedges2, free2)
            rec["star2"] = s2
            rec["type1"] = block_type(mu2l, nu2l, free2)
            anchors.append(osy.Anchor(7, 1, mu2l, nu2l, tuple(kedges2), True))
    elif mode == "k3":
        path, idx, tlim = sys.argv[2], int(sys.argv[3]), float(sys.argv[4])
        cls = json.load(open(path))["classes"][idx]
        free = [4, 5, 6]
        mu0, nu0 = global_star(cls["mu"], cls["nu"], [1, 2, 3], free)
        rec = {"mode": mode, "class": idx, "orbit": cls["orbit"], "anchors": "0",
               "type0": block_type(mu0, nu0, free), "tlim": tlim}
        anchors = [osy.Anchor(7, 0, mu0, nu0, (1, 2, 3), True)]
    else:
        raise SystemExit(__doc__)
    rec["mu0"] = [mu0[z] for z in range(2, 14)]
    rec["nu0"] = [nu0[z] for z in range(2, 14)]
    t0 = time.time()
    aw_tlim = float(os.environ.get("AW_TLIM", "600"))
    aw_rounds = int(os.environ.get("AW_ROUNDS", "40"))
    rec = run_pipeline(rec, anchors, tlim, aw_tlim, aw_rounds)
    rec["wall_s"] = round(time.time() - t0, 1)
    with open(out, "w") as fh:
        json.dump(rec, fh)
    short = {k: v for k, v in rec.items() if k not in ("solution_anchor0", "mu0", "nu0", "farkas", "star2")}
    print(json.dumps(short), flush=True)


if __name__ == "__main__":
    main()
