"""MILP feasibility of the q0 vertex-level system with an exact kind-2 graph K.  EXPLORED.

Rows from q0_rows.build_rows (audited against all 363 controls by q0_audit.py).
k = 14 is not encoded (no 1-factor, no lambda/mu rows on A_W), so feasibility is
expected and only infeasibility would be news.  HiGHS via scipy.optimize.milp.

Usage: python3 -I q0_milp.py KSPEC [TLIM] [MODE]
KSPEC: "empty" | "relax" (no K rows) | pairs like "01,02" (kind-2 pairs among 0..6).
MODE:  "full" (default) | "star" (no x rows) | "lp" (LP relaxation).
"""
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import q0_rows as qr  # noqa: E402

M = 7
kspec = sys.argv[1]
TLIM = float(sys.argv[2]) if len(sys.argv) > 2 else 200.0
MODE = sys.argv[3] if len(sys.argv) > 3 else "full"
KE = None
if kspec not in ("empty", "relax"):
    KE = set()
    for tok in kspec.split(","):
        i, j = int(tok[0]), int(tok[1])
        KE.add((min(i, j), max(i, j)))
elif kspec == "empty":
    KE = set()

L = qr.layout(M)
rows = qr.build_rows(L, K_edges=KE, include_x=(MODE != "star"))
NV = L["nv_tot"]
print(f"K={kspec} mode={MODE} vars {NV} rows {len(rows)}")

ri, ci, dat = [], [], []
lb = np.zeros(len(rows))
ub = np.zeros(len(rows))
for r, (fam, cnt, l, h) in enumerate(rows):
    lb[r], ub[r] = l, h
    for i, v in cnt.items():
        ri.append(r)
        ci.append(i)
        dat.append(v)
A = sp.csr_matrix((dat, (ri, ci)), shape=(len(rows), NV))
t0 = time.time()
res = milp(c=np.zeros(NV), constraints=LinearConstraint(A, lb, ub),
           integrality=np.zeros(NV) if MODE == "lp" else np.ones(NV),
           bounds=Bounds(0, 1),
           options={"time_limit": TLIM, "disp": False, "presolve": True})
print(f"status {res.status} ({res.message.splitlines()[0][:70]}) {time.time() - t0:.1f}s")
if res.x is not None:
    x = res.x if MODE == "lp" else np.round(res.x).astype(int)
    bad = int((A @ x < lb - 0.5).sum() + (A @ x > ub + 0.5).sum()) if MODE != "lp" \
        else int((A @ x < lb - 1e-6).sum() + (A @ x > ub + 1e-6).sum())
    print("point found, row violations:", bad)

if res.status == 2:
    # Farkas-style: min t s.t. lb - t <= A x <= ub + t, x in [0,1]
    n = NV
    M1 = sp.hstack([A, -np.ones((A.shape[0], 1))])
    M2 = sp.hstack([-A, -np.ones((A.shape[0], 1))])
    A2 = sp.vstack([M1, M2]).tocsr()
    b2 = np.concatenate([ub, -lb])
    c2 = np.zeros(n + 1)
    c2[n] = 1.0
    r2 = linprog(c2, A_ub=A2, b_ub=b2, bounds=[(0, 1)] * n + [(0, None)], method="highs-ds")
    print(f"phase-1 LP: status {r2.status} min t = {r2.x[n] if r2.x is not None else None}")
    if r2.x is not None and r2.x[n] > 1e-9:
        # duals of A x - t <= ub are mu1 <= 0; of -A x - t <= -lb are mu2 <= 0
        mu1 = r2.ineqlin.marginals[:A.shape[0]]
        mu2 = r2.ineqlin.marginals[A.shape[0]:]
        lam = -(mu1 - mu2)   # sign convention: lam . rows = 0, lam . b != 0
        nz = np.nonzero(np.abs(lam) > 1e-9)[0]
        At_lam = np.asarray(A.T @ lam).ravel()
        print(f"Farkas support: {len(nz)} rows; ||A^T lam||_inf = {np.abs(At_lam).max():.2e}")
        act = np.where(lam > 0, lb, ub)   # active side per multiplier sign
        print("lam . b_active =", float(lam @ act), " lam sum =", float(lam.sum()))
        from collections import Counter
        print("families:", dict(Counter(rows[r][0] for r in nz)))
        for r in nz:
            print(f"  row {r} {rows[r][0]} lam={lam[r]:+.4f} lb={lb[r]} ub={ub[r]} "
                  f"len={len(rows[r][1])}")
