"""Per-K consistency table for the q0 vertex-level system.  EXPLORED.

For each open kind-2 graph K of docs/hz2_paths/10_open_cubes.txt (and the empty K):
  * GF(2) rank/consistency of all integer rows reduced mod 2 (bit equalities reduce
    to XOR form, valid images of the integer rows);
  * LP feasibility of the integer rows over [0,1] (a Farkas certificate here would
    be a counting argument).
k = 14 is not encoded; every row is k-general (screened on the 363 controls).
Usage: python3 -I q0_perK.py
"""
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import q0_rows as qr  # noqa: E402

OPEN = [
    ("0", set()),
    ("1009", {(0, 1)}),
    ("1002", {(0, 1), (2, 3)}),
    ("1008", {(0, 1), (0, 2)}),
    ("1007", {(0, 1), (0, 2), (1, 2)}),
    ("1006", {(0, 1), (0, 2), (0, 3)}),
    ("897", {(0, 1), (2, 3), (4, 5)}),
    ("1004", {(0, 1), (0, 2), (1, 3)}),
    ("985", {(0, 3), (0, 4), (1, 2)}),
    ("278", {(0, 5), (0, 6), (1, 2), (3, 4)}),
    ("899", {(0, 1), (0, 4), (1, 5), (2, 3)}),
    ("901", {(0, 3), (0, 4), (0, 5), (1, 2)}),
    ("951", {(0, 2), (0, 3), (1, 4), (1, 5)}),
    ("989", {(0, 2), (0, 3), (1, 2), (1, 4)}),
    ("994", {(0, 1), (0, 3), (0, 4), (1, 2)}),
    ("999", {(0, 1), (0, 2), (0, 3), (0, 4)}),
    ("1005", {(0, 1), (0, 2), (0, 3), (1, 2)}),
    ("958", {(0, 1), (0, 3), (0, 4), (0, 5), (1, 2)}),
    ("993", {(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)}),
    ("998", {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2)}),
]

M = 7
L = qr.layout(M)
NV = L["nv_tot"]


def gf2(rows):
    piv = {}
    for fam, cnt, lb, ub in rows:
        v = 0
        for i, c in cnt.items():
            if c & 1:
                v ^= 1 << i
        r = (ub if lb == ub else lb) & 1
        # equalities only mod 2; inequalities K- are skipped (0 <= sum <= 1 has no
        # single mod 2 image)
        if lb != ub:
            continue
        cur, crhs = v, r
        while cur:
            p = (cur & -cur).bit_length() - 1
            if p in piv:
                pv, prhs = piv[p]
                cur ^= pv
                crhs ^= prhs
            else:
                piv[p] = (cur, crhs)
                break
        if cur == 0 and crhs == 1:
            return len(piv), "INCONSISTENT"
    return len(piv), "consistent"


def lp(rows):
    eq_r, eq_i, eq_d, eq_b = [], [], [], []
    ub_r, ub_i, ub_d, ub_b = [], [], [], []
    neq = nub = 0
    for fam, cnt, l, h in rows:
        if l == h:
            for i, v in cnt.items():
                eq_r.append(neq)
                eq_i.append(i)
                eq_d.append(v)
            eq_b.append(h)
            neq += 1
        else:
            for i, v in cnt.items():
                ub_r.append(nub)
                ub_i.append(i)
                ub_d.append(v)
            ub_b.append(h)
            nub += 1
            for i, v in cnt.items():
                ub_r.append(nub)
                ub_i.append(i)
                ub_d.append(-v)
            ub_b.append(-l)
            nub += 1
    Aeq = sp.csr_matrix((eq_d, (eq_r, eq_i)), shape=(neq, NV))
    Aub = sp.csr_matrix((ub_d, (ub_r, ub_i)), shape=(nub, NV))
    res = linprog(np.zeros(NV), A_ub=Aub if nub else None, b_ub=ub_b if nub else None,
                  A_eq=Aeq if neq else None, b_eq=eq_b if neq else None,
                  bounds=[(0, 1)] * NV, method="highs")
    if res.status == 0:
        return "feasible"
    return f"status {res.status}"


print(f"{'K':6s} {'|K|':3s} {'rows':5s} {'GF2 rank':8s} {'GF2':12s} {'LP':24s} s")
for name, K in OPEN:
    rows = qr.build_rows(L, K_edges=K, include_x=True)
    t0 = time.time()
    rank, verdict = gf2(rows)
    lpv = lp(rows)
    print(f"{name:6s} {len(K):3d} {len(rows):5d} {rank:8d} {verdict:12s} {lpv:24s} "
          f"{time.time() - t0:.1f}")
    sys.stdout.flush()
