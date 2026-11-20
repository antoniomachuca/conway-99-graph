#!/usr/bin/env python3
"""Prompt 41, lead 2.3 (candidate C3): exact search for sigma at a kappa_e = 0 star.

Given a star (mu, nu) on the 12 points off E_e (local points 0..11, twin x^1), let S be the
60 non-mu-pairs and N = 2J - P_nu - P_tau - P_{nu mu} - P_{mu nu}. The search decides whether
a fixed-point-free involution sigma of S exists with
    N = sum_{T in S} 1_T 1_{sigma T}^T,
i.e. a perfect matching of S whose pairs {T, U} add 1_T 1_U^T + 1_U 1_T^T up to N.
DPLL on pair variables: a node with one feasible partner is forced, a cell whose remaining
capacity equals its residual forces its pairs, otherwise branch on the alive node with
fewest feasible partners. --order 1 breaks ties by lowest index and tries partners in
increasing order; --order 2 by highest index, partners in decreasing order.
Every sigma found is re-verified by an independent recomputation of B Sigma B^T against a
second evaluation of the formula (permutation matrices).

Usage: python3 -I sigma_search.py CLASSES.json OUT.jsonl --order {1,2} [--from I --to J]
       [--node-limit L] [--budget SECONDS]
Classes failing the pattern law or with a negative N entry are skipped (recorded).
"""
import argparse
import itertools
import json
import sys
import time

import numpy as np


def nmatrix(mu, nu):
    N = np.full((12, 12), 2, dtype=np.int64)
    for x in range(12):
        for z in (nu[x], x ^ 1, nu[mu[x]], mu[nu[x]]):
            N[x, z] -= 1
    return N


def nmatrix_perm(mu, nu):
    """Second evaluation: 2J minus four permutation matrices."""
    def P(f):
        M = np.zeros((12, 12), dtype=np.int64)
        M[np.arange(12), f] = 1
        return M
    tau = np.arange(12) ^ 1
    mu, nu = np.asarray(mu), np.asarray(nu)
    return 2 * np.ones((12, 12), dtype=np.int64) - P(nu) - P(tau) - P(nu[mu]) - P(mu[nu])


class Search:
    def __init__(self, mu, nu, order, node_limit):
        self.order = order
        self.node_limit = node_limit
        self.nodes_visited = 0
        self.N = nmatrix(mu, nu)
        self.S = [frozenset(q) for q in itertools.combinations(range(12), 2) if mu[q[0]] != q[1]]
        assert len(self.S) == 60
        self.cells = [(x, z) for x in range(12) for z in range(x, 12)]
        cid = {c: k for k, c in enumerate(self.cells)}
        self.r0 = np.array([self.N[x, z] for (x, z) in self.cells], dtype=np.int64)
        pi, pj, idx, amt = [], [], [], []
        for i, j in itertools.combinations(range(60), 2):
            A, B = self.S[i], self.S[j]
            # cell {x, z}, x != z, receives [x in A][z in B] + [x in B][z in A]; cell (x, x)
            # receives 2 [x in A cap B]
            contrib = {}
            for (x, z) in self.cells:
                if x == z:
                    v = 2 * int(x in A and x in B)
                else:
                    v = int(x in A and z in B) + int(x in B and z in A)
                if v:
                    contrib[cid[(x, z)]] = v
            if all(self.r0[c] >= v for c, v in contrib.items()):
                ks = sorted(contrib)
                pi.append(i)
                pj.append(j)
                idx.append(ks + [ks[-1]] * (4 - len(ks)))
                amt.append([contrib[c] for c in ks] + [0] * (4 - len(ks)))
        self.pi = np.array(pi)
        self.pj = np.array(pj)
        self.idx = np.array(idx)
        self.amt = np.array(amt)
        self.np = len(pi)

    def feasible(self, r, alive, dead):
        ok = alive[self.pi] & alive[self.pj] & ~dead
        ok &= (r[self.idx] >= self.amt).all(1)
        return ok

    def run(self):
        r = self.r0.copy()
        alive = np.ones(60, dtype=bool)
        dead = np.zeros(self.np, dtype=bool)
        sol = self.dfs(r, alive, dead, [])
        return sol

    def dfs(self, r, alive, dead, chosen):
        self.nodes_visited += 1
        if self.node_limit and self.nodes_visited > self.node_limit:
            raise TimeoutError
        r = r.copy()
        alive = alive.copy()
        chosen = list(chosen)
        # propagation
        while True:
            if not alive.any():
                return chosen if not r.any() else None
            ok = self.feasible(r, alive, dead)
            deg = np.bincount(self.pi[ok], minlength=60) + np.bincount(self.pj[ok], minlength=60)
            if (deg[alive] == 0).any():
                return None
            cap = np.bincount(self.idx[ok].ravel(), weights=self.amt[ok].ravel(), minlength=len(r))
            if (cap < r).any():
                return None
            forced = None
            ones = np.nonzero(alive & (deg == 1))[0]
            if len(ones):
                i = ones[0] if self.order == 1 else ones[-1]
                ks = np.nonzero(ok & ((self.pi == i) | (self.pj == i)))[0]
                forced = [ks[0]]
            else:
                tight = np.nonzero((cap == r) & (r > 0))[0]
                if len(tight):
                    c = tight[0] if self.order == 1 else tight[-1]
                    forced = list(np.nonzero(ok & (self.idx == c).any(1))[0])
            if forced is None:
                break
            for k in forced:
                i, j = self.pi[k], self.pj[k]
                if not (alive[i] and alive[j]):
                    return None
                if (r[self.idx[k]] < self.amt[k]).any():
                    return None
                np.subtract.at(r, self.idx[k], self.amt[k])
                alive[i] = alive[j] = False
                chosen.append(int(k))
        # branch on the alive node with fewest feasible partners
        cand = np.nonzero(alive)[0]
        dmin = deg[cand].min()
        tied = cand[deg[cand] == dmin]
        i = tied[0] if self.order == 1 else tied[-1]
        ks = list(np.nonzero(ok & ((self.pi == i) | (self.pj == i)))[0])
        if self.order == 2:
            ks.reverse()
        dead = dead.copy()
        for k in ks:
            r2 = r.copy()
            np.subtract.at(r2, self.idx[k], self.amt[k])
            a2 = alive.copy()
            a2[self.pi[k]] = a2[self.pj[k]] = False
            res = self.dfs(r2, a2, dead, chosen + [int(k)])
            if res is not None:
                return res
            dead[k] = True
        return None

    def verify(self, sol, mu, nu):
        sigma = {}
        for k in sol:
            i, j = int(self.pi[k]), int(self.pj[k])
            if i in sigma or j in sigma:
                return False
            sigma[i], sigma[j] = j, i
        if sorted(sigma) != list(range(60)) or any(sigma[i] == i for i in sigma):
            return False
        M = np.zeros((12, 12), dtype=np.int64)
        for i in range(60):
            a = np.zeros(12, dtype=np.int64)
            b = np.zeros(12, dtype=np.int64)
            a[list(self.S[i])] = 1
            b[list(self.S[sigma[i]])] = 1
            M += np.outer(a, b)
        return bool(np.array_equal(M, nmatrix_perm(mu, nu)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("classes")
    ap.add_argument("out")
    ap.add_argument("--order", type=int, choices=(1, 2), required=True)
    ap.add_argument("--from", dest="lo", type=int, default=0)
    ap.add_argument("--to", dest="hi", type=int, default=10 ** 9)
    ap.add_argument("--node-limit", type=int, default=200000)
    ap.add_argument("--budget", type=float, default=250.0)
    args = ap.parse_args()
    T0 = time.time()
    classes = json.load(open(args.classes))
    done = 0
    with open(args.out, "a") as fo:
        for rec in classes:
            if not (args.lo <= rec["id"] < args.hi):
                continue
            if time.time() - T0 > args.budget:
                print(f"budget reached before class {rec['id']}", flush=True)
                break
            mu, nu = rec["mu"], rec["nu"]
            row = {"id": rec["id"], "order": args.order, "pattern": rec["pattern"],
                   "fix": rec["fix"], "nO": len(rec["O"]), "nI": len(rec["I"])}
            if rec["pattern"] not in ([6], [4, 2], [2, 2, 2]):
                row["verdict"] = "skip_pattern"
            elif rec["Nmin"] < 0:
                row["verdict"] = "skip_C4_sign"
            else:
                t = time.time()
                s = Search(mu, nu, args.order, args.node_limit)
                try:
                    sol = s.run()
                    if sol is None:
                        row["verdict"] = "no_sigma"
                    else:
                        row["verdict"] = "sigma" if s.verify(sol, mu, nu) else "VERIFY_FAIL"
                        row["sigma_pairs"] = [[sorted(s.S[int(s.pi[k])]), sorted(s.S[int(s.pj[k])])]
                                              for k in sol]
                except TimeoutError:
                    row["verdict"] = "node_limit"
                row["nodes"] = s.nodes_visited
                row["pairs"] = s.np
                row["sec"] = round(time.time() - t, 3)
            fo.write(json.dumps(row) + "\n")
            fo.flush()
            done += 1
    print(f"wrote {done} rows in {time.time() - T0:.1f} s", flush=True)


if __name__ == "__main__":
    main()
