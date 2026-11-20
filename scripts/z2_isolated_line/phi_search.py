#!/usr/bin/env python3
"""Prompt 41, lead 2.3 (candidate C3b): exact search for Phi at a kappa_e = 0 star.

Local points 0..11 off E_e, twin x^1. W = the 60 pairs of points on distinct edges, tau acts
by twinning both points (30 orbits). S = the 60 non-mu-pairs. The search decides whether a
bijection Phi : W -> S exists with
  (B)  #{v in W : z in v, x in Phi(v)} = R(z,x) = 2 - [x=z] - [x=z'] - [x=mu z] - [x=nu z'],
  (C4) #{v in W : x in Phi(v), z in Phi(tau v)} = N(x,z)
                                     = 2 - [z=nu x] - [z=x'] - [z=nu mu x] - [z=mu nu x].
Exact cover with multiplicities. Options: one per orbit {v, tau v} and pair (A, B) of distinct
non-mu-pairs (Phi(v) = A, Phi(tau v) = B). Items: the 30 orbits and the 60 non-mu-pairs
(exactly once), the 144 cells of R and the 78 cells of N (exact multiplicity). Propagation:
an item whose remaining capacity equals its residual forces all its options; branching on the
item with fewest choices, trying its options in turn and excluding each one after it fails.
--order 1 tries options in increasing index and breaks ties low; --order 2 the reverse.
A solution is re-verified by recomputing R and N from Phi directly against a second
(permutation-matrix) evaluation of the formulas.

Usage: python3 -I phi_search.py CLASSES.json OUT.jsonl --order {1,2} --ids I,J,...
       [--node-limit L] [--class-budget SECONDS] [--budget SECONDS]
"""
import argparse
import itertools
import json
import time

import numpy as np


def perm(f):
    M = np.zeros((12, 12), dtype=np.int64)
    M[np.arange(12), np.asarray(f)] = 1
    return M


def formulas_perm(mu, nu):
    mu, nu = np.asarray(mu), np.asarray(nu)
    tau = np.arange(12) ^ 1
    J2 = 2 * np.ones((12, 12), dtype=np.int64)
    R = J2 - np.eye(12, dtype=np.int64) - perm(tau) - perm(mu) - perm(nu[tau])
    N = J2 - perm(nu) - perm(tau) - perm(nu[mu]) - perm(mu[nu])
    return R, N


def to_bits(idx_list, n):
    a = np.zeros(n + (-n) % 8, dtype=np.uint8)
    a[np.asarray(idx_list, dtype=np.int64)] = 1
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")


def from_bits(x, n):
    nb = (n + 7) // 8
    b = np.frombuffer(x.to_bytes(nb, "little"), dtype=np.uint8)
    return np.nonzero(np.unpackbits(b, bitorder="little")[:n])[0]


class PhiSearch:
    def __init__(self, mu, nu, order, node_limit, deadline):
        self.mu, self.nu = mu, nu
        self.order = order
        self.node_limit = node_limit
        self.deadline = deadline
        self.visited = 0
        self.S = [frozenset(q) for q in itertools.combinations(range(12), 2) if mu[q[0]] != q[1]]
        self.sidx = {s: i for i, s in enumerate(self.S)}
        Wl = [frozenset(q) for q in itertools.combinations(range(12), 2) if q[0] // 2 != q[1] // 2]
        self.orbits = []
        seen = set()
        for v in Wl:
            if v in seen:
                continue
            tv = frozenset(y ^ 1 for y in v)
            seen |= {v, tv}
            self.orbits.append((v, tv))
        assert len(self.S) == 60 and len(self.orbits) == 30
        R0 = np.full((12, 12), 2, dtype=np.int64)
        N0 = np.full((12, 12), 2, dtype=np.int64)
        for z in range(12):
            for x in (z, z ^ 1, mu[z], nu[z ^ 1]):
                R0[z, x] -= 1
            for w in (nu[z], z ^ 1, nu[mu[z]], mu[nu[z]]):
                N0[z, w] -= 1
        self.R0, self.N0 = R0, N0
        ncells = [(x, z) for x in range(12) for z in range(x, 12)]
        self.ncid = {c: k for k, c in enumerate(ncells)}
        # item layout
        self.I_ORB, self.I_S, self.I_R, self.I_N = 0, 30, 90, 234
        self.nitems = 234 + len(ncells)
        res0 = [1] * 90 + [int(R0[z, x]) for z in range(12) for x in range(12)] + \
               [int(N0[x, z]) for (x, z) in ncells]
        self.res0 = res0
        opt_items, opt_amts, opt_desc = [], [], []
        for o, (v, tv) in enumerate(self.orbits):
            for A in self.S:
                ra = [self.I_R + 12 * z + x for z in v for x in A]
                if any(res0[it] < 1 for it in ra):
                    continue
                for B in self.S:
                    if B == A:
                        continue
                    rb = [self.I_R + 12 * z + x for z in tv for x in B]
                    if any(res0[it] < 1 for it in rb):
                        continue
                    nc = {}
                    for x in A:
                        for z in B:
                            c = self.I_N + self.ncid[(min(x, z), max(x, z))]
                            nc[c] = nc.get(c, 0) + (2 if x == z else 1)
                    # cell {x,z} gets [x in A][z in B] + [x in B][z in A]; the loop over
                    # x in A, z in B visits each unordered cell once per ordered occurrence
                    # with x in A, z in B, which is exactly that sum
                    if any(res0[c] < a for c, a in nc.items()):
                        continue
                    its = [self.I_ORB + o, self.I_S + self.sidx[A], self.I_S + self.sidx[B]] + ra + rb
                    ams = [1] * len(its)
                    for c, a in sorted(nc.items()):
                        its.append(c)
                        ams.append(a)
                    opt_items.append(its)
                    opt_amts.append(ams)
                    opt_desc.append((o, self.sidx[A], self.sidx[B]))
        self.nopt = len(opt_items)
        self.opt_items = opt_items
        self.opt_amts = opt_amts
        self.opt_desc = opt_desc
        lists = [[] for _ in range(self.nitems)]
        lists2 = [[] for _ in range(self.nitems)]
        for k, (its, ams) in enumerate(zip(opt_items, opt_amts)):
            for it, a in zip(its, ams):
                lists[it].append(k)
                if a == 2:
                    lists2[it].append(k)
        self.cover = [to_bits(l, self.nopt) if l else 0 for l in lists]
        self.cover2 = [to_bits(l, self.nopt) if l else 0 for l in lists2]
        self.all_bits = (1 << self.nopt) - 1

    def include(self, k, res, alive):
        for it, a in zip(self.opt_items[k], self.opt_amts[k]):
            r = res[it] - a
            if r < 0:
                return None
            res[it] = r
            if r == 0:
                alive &= ~self.cover[it]
            elif r == 1:
                alive &= ~self.cover2[it]
        return alive

    def solve(self):
        res = list(self.res0)
        alive = self.all_bits
        # options must fit the initial residuals (already filtered); apply r == 1 for 2-cells
        for it in range(self.nitems):
            if res[it] == 1:
                alive &= ~self.cover2[it]
            elif res[it] == 0:
                alive &= ~self.cover[it]
        return self.dfs(res, alive, [])

    def dfs(self, res, alive, chosen):
        self.visited += 1
        if self.node_limit and self.visited > self.node_limit:
            raise TimeoutError("nodes")
        if time.time() > self.deadline:
            raise TimeoutError("time")
        res = list(res)
        chosen = list(chosen)
        while True:
            if all(r == 0 for r in res):
                return chosen
            best, best_theta, forced_item = None, None, None
            for it in range(self.nitems):
                r = res[it]
                if r == 0:
                    continue
                cb = alive & self.cover[it]
                cnt = cb.bit_count()
                cap = cnt + (alive & self.cover2[it]).bit_count()
                if cap < r:
                    return None
                if cap == r:
                    forced_item = it
                    break
                theta = cnt - r + 1
                if best_theta is None or theta < best_theta or (theta == best_theta and self.order == 2):
                    best, best_theta = it, theta
            if forced_item is None:
                break
            ks = from_bits(alive & self.cover[forced_item], self.nopt)
            for k in ks:
                k = int(k)
                if not (alive >> k) & 1:
                    return None
                alive = self.include(k, res, alive)
                if alive is None:
                    return None
                chosen.append(k)
        ks = [int(k) for k in from_bits(alive & self.cover[best], self.nopt)]
        if self.order == 2:
            ks.reverse()
        for k in ks:
            if not (alive >> k) & 1:
                continue
            res2 = list(res)
            a2 = self.include(k, res2, alive)
            if a2 is not None:
                out = self.dfs(res2, a2, chosen + [k])
                if out is not None:
                    return out
            alive &= ~(1 << k)
        return None

    def verify(self, sol):
        Phi = {}
        for k in sol:
            o, ia, ib = self.opt_desc[k]
            v, tv = self.orbits[o]
            if v in Phi or tv in Phi:
                return False
            Phi[v], Phi[tv] = self.S[ia], self.S[ib]
        if len(Phi) != 60 or len(set(Phi.values())) != 60:
            return False
        if any(self.mu[min(s)] == max(s) for s in Phi.values()):
            return False
        R = np.zeros((12, 12), dtype=np.int64)
        N = np.zeros((12, 12), dtype=np.int64)
        for v, s in Phi.items():
            tv = frozenset(y ^ 1 for y in v)
            for z in v:
                for x in s:
                    R[z, x] += 1
            for x in s:
                for z in Phi[tv]:
                    N[x, z] += 1
        Rf, Nf = formulas_perm(self.mu, self.nu)
        return bool(np.array_equal(R, Rf) and np.array_equal(N, Nf))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("classes")
    ap.add_argument("out")
    ap.add_argument("--order", type=int, choices=(1, 2), required=True)
    ap.add_argument("--ids", required=True)
    ap.add_argument("--node-limit", type=int, default=0)
    ap.add_argument("--class-budget", type=float, default=60.0)
    ap.add_argument("--budget", type=float, default=250.0)
    args = ap.parse_args()
    T0 = time.time()
    classes = {r["id"]: r for r in json.load(open(args.classes))}
    ids = [int(s) for s in args.ids.split(",") if s]
    with open(args.out, "a") as fo:
        for i in ids:
            if time.time() - T0 > args.budget:
                print(f"budget reached before class {i}", flush=True)
                break
            rec = classes[i]
            mu, nu = rec["mu"], rec["nu"]
            row = {"id": i, "order": args.order, "pattern": rec["pattern"], "fix": rec["fix"],
                   "nO": len(rec["O"]), "nI": len(rec["I"])}
            if rec["pattern"] not in ([6], [4, 2], [2, 2, 2]) or rec["Nmin"] < 0:
                row["verdict"] = "skip"
            else:
                t = time.time()
                deadline = min(t + args.class_budget, T0 + args.budget)
                s = PhiSearch(mu, nu, args.order, args.node_limit, deadline)
                row["options"] = s.nopt
                row["build_sec"] = round(time.time() - t, 2)
                try:
                    sol = s.solve()
                    if sol is None:
                        row["verdict"] = "no_phi"
                    else:
                        row["verdict"] = "phi" if s.verify(sol) else "VERIFY_FAIL"
                        row["phi"] = [[sorted(s.orbits[s.opt_desc[k][0]][0]),
                                       sorted(s.S[s.opt_desc[k][1]]), sorted(s.S[s.opt_desc[k][2]])]
                                      for k in sol]
                except TimeoutError as ex:
                    row["verdict"] = "limit_" + str(ex)
                row["nodes"] = s.visited
                row["sec"] = round(time.time() - t, 2)
            fo.write(json.dumps(row) + "\n")
            fo.flush()
            print(i, row["verdict"], row.get("options"), row.get("nodes"), row.get("sec"), flush=True)
    print(f"done in {time.time() - T0:.1f} s", flush=True)


if __name__ == "__main__":
    main()
