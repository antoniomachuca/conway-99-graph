"""The A_W stage of note 22 section 3.4, for any m.  EXPLORED tool (prompt 31b section 1.3).

Given the star (mu, nu) at u = 2e and one option (Phi_u(v), Phi_u(tv)) per orbit of W, the
incidence C of W against N(L), L = {a, u, u'}, is fixed.  Its 3(2m - 2) columns are the points z
off E_e, the far vertices {u, z} and the far vertices {u', z}.  Look for the adjacency A_W on W:
  * 0-1, symmetric, t-invariant, A_W(v, tv) = 0 (an edge v - tv would put a in its line);
  * degree k - 6;
  * exact cover (INT): A_W C = R = 2J - C(I + A_N), A_N the cubic graph on N(L);
  * lambda/mu inside W: (A_W^2)(v, w) = 2 - A_W(v, w) - (C C^T)(v, w) for v != w.
The last family is quadratic.  It is added by row generation: the rows of the violated pairs
(products linearized, p <= a1, p <= a2, p >= a1 + a2 - 1) are added and the MILP is solved again.
All rows are k-general.  A solution of every family is the whole graph on the 99 vertices.
"""
import time

import numpy as np

import optsys as osy

TW = osy.TW


def c_and_r(m, an, sol):
    n = 2 * m - 2
    P = an.points
    pidx = {z: i for i, z in enumerate(P)}
    sol = sorted(sol)
    N = len(sol)
    assert [o[0] for o in sol] == list(range(N)), "one option per orbit"
    C = np.zeros((2 * N, 3 * n), dtype=np.int64)
    for (oi, v, tv, A, B) in sol:
        tA, tB = osy.tw_mask(A, m), osy.tw_mask(B, m)
        for f, (w, Pm, Qm) in enumerate(((v, A, tB), (tv, B, tA))):
            r = 2 * oi + f
            for z in osy.bits(w):
                C[r, pidx[z]] = 1
            for z in osy.bits(Pm):
                C[r, n + pidx[z]] = 1
            for z in osy.bits(Qm):
                C[r, 2 * n + pidx[z]] = 1
    AN = np.zeros((3 * n, 3 * n), dtype=np.int64)
    mu, nu = an.mu, an.nu

    def link(i, j):
        AN[i, j] = AN[j, i] = 1

    for z in P:
        link(pidx[z], pidx[TW(z)])
        link(pidx[z], n + pidx[z])
        link(pidx[z], 2 * n + pidx[z])
        link(n + pidx[z], n + pidx[mu[z]])
        link(2 * n + pidx[z], 2 * n + pidx[TW(mu[TW(z)])])
        link(n + pidx[z], 2 * n + pidx[TW(nu[z])])
    assert (AN.sum(axis=1) == 3).all(), "A_N is not cubic"
    R = 2 - C - C @ AN
    return C, AN, R


class AWModel:
    def __init__(self, m, k, C, R):
        self.m, self.k, self.C, self.R = m, k, C, R
        self.N = C.shape[0] // 2
        self.pairs = {}
        for o1 in range(self.N):
            for o2 in range(o1 + 1, self.N):
                self.pairs[(o1, o2)] = len(self.pairs)
        self.nv = 2 * len(self.pairs)
        self.lin = []       # (coef dict, lo, hi)
        self.prod = {}      # (var1, var2) -> aux index

    def var(self, vi, wi):
        o1, f1 = divmod(vi, 2)
        o2, f2 = divmod(wi, 2)
        if o1 == o2:
            return None
        if o1 > o2:
            o1, f1, o2, f2 = o2, f2, o1, f1
        return 2 * self.pairs[(o1, o2)] + (f1 ^ f2)

    def exact_rows(self):
        C, R = self.C, self.R
        for o in range(self.N):
            vi = 2 * o
            for y in range(C.shape[1] + 1):
                coef = {}
                for wi in range(2 * self.N):
                    j = self.var(vi, wi)
                    if j is None:
                        continue
                    c = 1 if y == C.shape[1] else int(C[wi, y])
                    if c:
                        coef[j] = coef.get(j, 0) + c
                rhs = self.k - 6 if y == C.shape[1] else int(R[vi, y])
                self.lin.append((coef, rhs, rhs))

    def aux(self, j1, j2):
        key = (min(j1, j2), max(j1, j2))
        if key not in self.prod:
            p = self.nv
            self.nv += 1
            self.prod[key] = p
            self.lin.append(({p: 1, key[0]: -1}, -np.inf, 0))
            self.lin.append(({p: 1, key[1]: -1}, -np.inf, 0))
            self.lin.append(({p: 1, key[0]: -1, key[1]: -1}, -1, np.inf))
        return self.prod[key]

    def lm_row(self, vi, wi, CC):
        coef = {}
        for u in range(2 * self.N):
            if u in (vi, wi):
                continue
            j1, j2 = self.var(vi, u), self.var(u, wi)
            if j1 is None or j2 is None:
                continue
            p = self.aux(j1, j2)
            coef[p] = coef.get(p, 0) + 1
        j = self.var(vi, wi)
        if j is not None:
            coef[j] = coef.get(j, 0) + 1
        rhs = 2 - int(CC[vi, wi])
        self.lin.append((coef, rhs, rhs))

    def solve(self, tlim):
        from scipy.optimize import milp, LinearConstraint, Bounds
        import scipy.sparse as sp
        ri, ci, dat, lo, hi = [], [], [], [], []
        for r, (coef, l, h) in enumerate(self.lin):
            for c, v in coef.items():
                ri.append(r)
                ci.append(c)
                dat.append(v)
            lo.append(l)
            hi.append(h)
        A = sp.csr_matrix((dat, (ri, ci)), shape=(len(self.lin), self.nv))
        res = milp(np.zeros(self.nv), constraints=[LinearConstraint(A, np.array(lo), np.array(hi))],
                   integrality=np.ones(self.nv), bounds=Bounds(0, 1),
                   options={"time_limit": tlim, "presolve": True})
        return res

    def adjacency(self, x):
        AW = np.zeros((2 * self.N, 2 * self.N), dtype=np.int64)
        for vi in range(2 * self.N):
            for wi in range(2 * self.N):
                j = self.var(vi, wi)
                if j is not None:
                    AW[vi, wi] = x[j]
        return AW


def lm_violations(AW, C, k):
    A2 = AW @ AW
    want = 2 - AW - C @ C.T
    np.fill_diagonal(want, k - 6)
    bad = np.argwhere(A2 != want)
    return [(int(i), int(j)) for i, j in bad if i < j]


def aw_stage(m, k, an, sol, tlim, rounds, AW_true=None):
    t0 = time.time()
    if not sol:
        return {"verdict": "W is empty (vacuous)"}
    C, AN, R = c_and_r(m, an, sol)
    out = {"R_min": int(R.min()), "R_max": int(R.max())}
    if R.min() < 0:
        out["verdict"] = "no A_W (R has a negative entry)"
        return out
    M = AWModel(m, k, C, R)
    M.exact_rows()
    out["vars0"] = M.nv
    out["rows0"] = len(M.lin)
    if AW_true is not None:
        x = np.zeros(M.nv, dtype=np.int64)
        for vi in range(2 * M.N):
            for wi in range(2 * M.N):
                j = M.var(vi, wi)
                if j is not None:
                    x[j] = AW_true[vi, wi]
        bad = 0
        for coef, l, h in M.lin:
            s = sum(v * x[c] for c, v in coef.items())
            bad += int(not (l <= s <= h))
        out["true_AW_violated_exact_rows"] = bad
        out["true_AW_lm_violations"] = len(lm_violations(AW_true, C, k))
    CC = C @ C.T
    hist = []
    for rnd in range(rounds):
        left = tlim - (time.time() - t0)
        if left <= 1:
            out["verdict"] = "A_W undecided (time)"
            break
        res = M.solve(left)
        st = {"round": rnd, "status": int(res.status), "vars": M.nv, "rows": len(M.lin),
              "s": round(time.time() - t0, 1)}
        if res.x is None:
            hist.append(st)
            if res.status == 2:
                out["verdict"] = ("no A_W: exact cover infeasible" if rnd == 0 else
                                  f"no A_W: exact cover + lambda/mu rows of round {rnd} infeasible")
            else:
                out["verdict"] = "A_W undecided (time)"
            break
        x = np.round(res.x).astype(np.int64)
        AW = M.adjacency(x)
        bad = lm_violations(AW, C, k)
        st["lm_violated_pairs"] = len(bad)
        hist.append(st)
        if rnd == 0:
            out["exact_cover"] = "feasible"
        if not bad:
            out["verdict"] = "A_W found, lambda/mu hold"
            out["AW"] = AW.tolist()
            break
        done = set()
        for vi, wi in bad:
            if vi % 2:
                vi, wi = vi ^ 1, wi ^ 1
            if (vi, wi) in done:
                continue
            done.add((vi, wi))
            M.lm_row(vi, wi, CC)
    else:
        out["verdict"] = f"A_W undecided ({rounds} rounds)"
    out["rounds"] = hist
    out["s"] = round(time.time() - t0, 1)
    return out
