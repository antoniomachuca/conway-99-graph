#!/usr/bin/env python3
"""Prompt 41, lead 2.3 (candidate C3b): local search for Phi, with a k = 22 calibration.

Same system as phi_search.py, for any number n = 2(m-1) of local points (twin x^1):
W = pairs on distinct edges, S = non-mu-pairs, Phi : W -> S a bijection, cost
  sum_{z,x} |R(z,x) - R0(z,x)| + sum_{x <= z} |N(x,z) - N0(x,z)|,
R0 = 2J - I - P_tau - P_mu - P_{nu tau},  N0 = 2J - P_nu - P_tau - P_{nu mu} - P_{mu nu}.
Moves swap Phi(v1), Phi(v2). Simulated annealing with restarts. Cost 0 is a solution; it is
re-verified by a direct recomputation.
  --cls I            star of K = empty class I (m = 7)
  --ctl CI:E         star of cache record CI at line E (control, m = 11); the cache Phi is
                     scored first (it must have cost 0)

Usage: python3 -I phi_anneal.py (--cls I --classes FILE | --ctl CI:E --cache FILE)
       --seed S --sweeps K --restarts Q
"""
import argparse
import itertools
import json
import math
import pickle
import random
import time

import numpy as np


class System:
    def __init__(self, n, mu, nu):
        self.n = n
        self.mu, self.nu = mu, nu
        self.W = [q for q in itertools.combinations(range(n), 2) if q[0] // 2 != q[1] // 2]
        self.S = [q for q in itertools.combinations(range(n), 2) if mu[q[0]] != q[1]]
        assert len(self.W) == len(self.S)
        self.widx = {q: i for i, q in enumerate(self.W)}
        self.tw = [self.widx[tuple(sorted((a ^ 1, b ^ 1)))] for (a, b) in self.W]
        self.R0 = np.full((n, n), 2, dtype=np.int64)
        self.N0 = np.full((n, n), 2, dtype=np.int64)
        for z in range(n):
            for x in (z, z ^ 1, mu[z], nu[z ^ 1]):
                self.R0[z, x] -= 1
            for w in (nu[z], z ^ 1, nu[mu[z]], mu[nu[z]]):
                self.N0[z, w] -= 1

    def tables(self, phi):
        n = self.n
        R = np.zeros((n, n), dtype=np.int64)
        N = np.zeros((n, n), dtype=np.int64)
        for v, s in enumerate(phi):
            for z in self.W[v]:
                for x in self.S[s]:
                    R[z, x] += 1
            for x in self.S[s]:
                for z in self.S[phi[self.tw[v]]]:
                    N[x, z] += 1
        return R, N

    def cost(self, R, N):
        iu = np.triu_indices(self.n)
        return int(np.abs(R - self.R0).sum() + np.abs((N - self.N0)[iu]).sum())


def anneal(sysm, rng, sweeps, T0=2.0, T1=0.05):
    n = sysm.n
    nw = len(sysm.W)
    phi = list(range(nw))
    rng.shuffle(phi)
    R, N = sysm.tables(phi)
    R = R.tolist()
    N = N.tolist()
    R0 = sysm.R0.tolist()
    N0 = sysm.N0.tolist()
    W, S, tw = sysm.W, sysm.S, sysm.tw

    def ncell(x, z):
        return (x, z) if x <= z else (z, x)

    cost = sysm.cost(np.array(R), np.array(N))
    best = cost
    steps = sweeps * nw
    for it in range(steps):
        T = T0 * (T1 / T0) ** (it / steps)
        v1 = rng.randrange(nw)
        v2 = rng.randrange(nw)
        if v1 == v2:
            continue
        dR = {}
        dN = {}
        s1, s2 = phi[v1], phi[v2]
        for z in W[v1]:
            for x in S[s1]:
                dR[(z, x)] = dR.get((z, x), 0) - 1
            for x in S[s2]:
                dR[(z, x)] = dR.get((z, x), 0) + 1
        for z in W[v2]:
            for x in S[s2]:
                dR[(z, x)] = dR.get((z, x), 0) - 1
            for x in S[s1]:
                dR[(z, x)] = dR.get((z, x), 0) + 1
        # N: terms of the orbits of v1 and v2; recompute them before and after
        orb = {v1, tw[v1], v2, tw[v2]}
        new = {v: phi[v] for v in orb}
        new[v1], new[v2] = s2, s1
        for v in orb:
            a_old, b_old = phi[v], phi[tw[v]]
            a_new, b_new = new[v], new.get(tw[v], phi[tw[v]])
            for x in S[a_old]:
                for z in S[b_old]:
                    if x <= z:
                        dN[(x, z)] = dN.get((x, z), 0) - 1
                    # cell {x,z}, x > z, is the transpose; N is symmetric as a whole sum,
                    # so the ordered entry (x, z) is tracked in the upper cell only when x <= z
            for x in S[a_new]:
                for z in S[b_new]:
                    if x <= z:
                        dN[(x, z)] = dN.get((x, z), 0) + 1
        delta = 0
        for (z, x), d in dR.items():
            if d:
                delta += abs(R[z][x] + d - R0[z][x]) - abs(R[z][x] - R0[z][x])
        for (x, z), d in dN.items():
            if d:
                delta += abs(N[x][z] + d - N0[x][z]) - abs(N[x][z] - N0[x][z])
        if delta <= 0 or rng.random() < math.exp(-delta / T):
            for (z, x), d in dR.items():
                R[z][x] += d
            for (x, z), d in dN.items():
                N[x][z] += d
            phi[v1], phi[v2] = s2, s1
            cost += delta
            if cost < best:
                best = cost
            if cost == 0:
                break
    return phi, cost, best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cls", type=int)
    ap.add_argument("--classes")
    ap.add_argument("--ctl")
    ap.add_argument("--cache")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--sweeps", type=int, default=2000)
    ap.add_argument("--restarts", type=int, default=3)
    ap.add_argument("--budget", type=float, default=250.0)
    args = ap.parse_args()
    T0 = time.time()
    if args.cls is not None:
        rec = {r["id"]: r for r in json.load(open(args.classes))}[args.cls]
        n, mu, nu = 12, rec["mu"], rec["nu"]
        tag = f"class {args.cls} pattern {rec['pattern']} O {rec['O']} I {rec['I']} fix {rec['fix']}"
        cache_phi = None
    else:
        ci, e = (int(s) for s in args.ctl.split(":"))
        c = pickle.load(open(args.cache, "rb"))[ci]
        m, p = c["m"], 2 * e
        P = [x for x in range(2 * m) if x // 2 != e]
        loc = {x: i for i, x in enumerate(P)}
        n = len(P)
        mu = [loc[c["mu"][p][x]] for x in P]
        nu = [loc[c["nu"][p][x]] for x in P]
        kap = sum(1 for (i, j) in c["K"] if e in (i, j))
        tag = f"control {c['graph']} record {ci} line {e} kappa {kap} n {n}"
        cache_phi = {}
        for v, (x, y) in enumerate(c["NE"]):
            if x // 2 != e and y // 2 != e:
                cache_phi[tuple(sorted((loc[x], loc[y])))] = tuple(sorted(loc[q] for q in c["phi"][p][v]))
    sysm = System(n, mu, nu)
    print(tag, "|W| =", len(sysm.W), flush=True)
    if cache_phi is not None:
        sidx = {q: i for i, q in enumerate(sysm.S)}
        phi = [sidx[cache_phi[w]] for w in sysm.W]
        R, N = sysm.tables(phi)
        print("cache Phi cost:", sysm.cost(R, N), flush=True)
    rng = random.Random(args.seed)
    for r in range(args.restarts):
        if time.time() - T0 > args.budget:
            print("budget reached", flush=True)
            break
        t = time.time()
        phi, cost, best = anneal(sysm, rng, args.sweeps)
        R, N = sysm.tables(phi)
        exact = sysm.cost(R, N)
        ok = exact == cost
        print(f"restart {r}: final cost {cost} (recomputed {exact}, consistent {ok}), best {best}, "
              f"{time.time() - t:.1f} s", flush=True)
        if exact == 0:
            bij = len(set(phi)) == len(phi)
            print("SOLUTION; bijection:", bij, "Phi:", [[list(sysm.W[v]), list(sysm.S[s])] for v, s in enumerate(phi)])
            break


if __name__ == "__main__":
    main()
