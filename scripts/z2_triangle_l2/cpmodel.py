"""CP-SAT version of TriangleEnc (same variables, same equations, linear sums native).

Run with ~/conway_scratch/venv_cpsat/bin/python3 -I.
Usage:
  cpmodel.py target <k> <level> [--delta0] [--gridctl] [--tauB 3,2,1] [--time T] [--workers W]
  cpmodel.py fixlink <edges> <level> <tri_index> <seed> [--time T] [--workers W]
      (Gate 0 known point: link of a control triangle fixed, E/AW free)
"""
import argparse
import json
import random
import sys
import time

from ortools.sat.python import cp_model

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from encode import TriangleEnc  # noqa: E402


class CPTriangle(TriangleEnc):
    def __init__(self, k, level):
        super().__init__(k, level)
        self.m = cp_model.CpModel()
        self.vars = {}
        self.gates = {}

    def var(self, *key):
        v = self.vars.get(key)
        if v is None:
            v = self.m.NewBoolVar("|".join(map(str, key)))
            self.vars[key] = v
        return v

    def AND(self, l1, l2):
        key = tuple(sorted((l1.Index(), l2.Index())))
        g = self.gates.get(key)
        if g is None:
            g = self.m.NewBoolVar("g")
            self.m.AddImplication(g, l1)
            self.m.AddImplication(g, l2)
            self.m.AddBoolOr([g, l1.Not(), l2.Not()])
            self.gates[key] = g
        return g

    @staticmethod
    def is_lit(x):
        return not (x is True or x is False or x is None)

    def prod(self, x, y):
        if x is False or y is False:
            return False
        if x is None or y is None:
            return None
        if x is True:
            return y
        if y is True:
            return x
        return self.AND(x, y)

    def build(self):
        n, k = self.n, self.k
        for u in range(n):
            for v in range(u + 1, n):
                self.adj(u, v)
        for u in range(n):
            if self.isW(u) and self.level < 2:
                continue
            lits, const = [], 0
            for v in range(n):
                a = self.adj(u, v)
                if a is True:
                    const += 1
                elif self.is_lit(a):
                    lits.append(a)
            self.m.Add(sum(lits) + const == k)
        for u in range(n):
            for v in range(u + 1, n):
                if self.isW(u) and self.isW(v):
                    continue
                auv = self.adj(u, v)
                lits, const, unknown = [], 0, False
                for x in range(n):
                    if x in (u, v):
                        continue
                    p = self.prod(self.adj(u, x), self.adj(v, x))
                    if p is None:
                        unknown = True
                    elif p is True:
                        const += 1
                    elif p is not False:
                        lits.append(p)
                if auv is True:
                    const += 1
                elif self.is_lit(auv):
                    lits.append(auv)
                if unknown:
                    self.m.Add(sum(lits) + const <= 2)
                else:
                    self.m.Add(sum(lits) + const == 2)
        # redundant structure: rows of TB, TC, S, EB, EC
        Z = self.Z
        for y in range(Z):
            self.m.AddExactlyOne([self.var("TB", min(x, y), max(x, y)) for x in range(Z) if x != y])
            self.m.AddExactlyOne([self.var("TC", min(x, y), max(x, y)) for x in range(Z) if x != y])
            self.m.AddExactlyOne([self.var("S", y, x) for x in range(Z)])
            self.m.AddExactlyOne([self.var("S", x, y) for x in range(Z)])
        return self

    def add_delta0(self):
        for i in range(self.Z // 2):
            self.m.AddBoolOr([l.Not() for l in self.grid_lits(i)])

    def add_gridctl(self):
        for l in self.grid_lits(0):
            self.m.Add(l == 1)
        a = self.alphas.index((2, 4))
        for y in (0, 1):
            self.m.Add(self.var("EB", a, y) == 0)
            self.m.Add(self.var("EC", a, y) == 0)

    def add_tauB(self, parts):
        assert sum(parts) == self.Z // 2
        mate, i0 = {}, 0
        for j in parts:
            edges = list(range(i0, i0 + j))
            if j == 1:
                mate[2 * i0], mate[2 * i0 + 1] = 2 * i0 + 1, 2 * i0
            else:
                for t, i in enumerate(edges):
                    nxt = edges[(t + 1) % j]
                    mate[2 * i + 1], mate[2 * nxt] = 2 * nxt, 2 * i + 1
            i0 += j
        for y in range(self.Z):
            for x in range(y + 1, self.Z):
                self.m.Add(self.var("TB", y, x) == int(mate[y] == x))


def solve(model, tlim, workers, log):
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = tlim
    s.parameters.num_workers = workers
    t0 = time.time()
    st = s.Solve(model)
    return s, s.StatusName(st), time.time() - t0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode")
    ap.add_argument("args", nargs="*")
    ap.add_argument("--delta0", action="store_true")
    ap.add_argument("--gridctl", action="store_true")
    ap.add_argument("--tauB", default="")
    ap.add_argument("--time", type=float, default=600)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--out", default="")
    a = ap.parse_args()
    if a.mode == "target":
        k, level = int(a.args[0]), int(a.args[1])
        e = CPTriangle(k, level).build()
        if a.delta0:
            e.add_delta0()
        if a.gridctl:
            e.add_gridctl()
        if a.tauB:
            e.add_tauB([int(x) for x in a.tauB.split(",")])
        info = {"mode": "target", "k": k, "level": level, "delta0": a.delta0, "gridctl": a.gridctl, "tauB": a.tauB}
    else:
        from plant import load, triangles, label, delta
        path, level, ti, seed = a.args[0], int(a.args[1]), int(a.args[2]), int(a.args[3])
        adj = load(path)
        k = len(adj[0])
        tris = triangles(adj)
        random.Random(seed).shuffle(tris)
        A, B, C = tris[ti]
        la, lb, lc, walpha = label(adj, A, B, C)
        e = CPTriangle(k, level).build()
        nfix = 0
        for key, v in list(e.vars.items()):
            t, i, j = key[0], key[1], key[2]
            if t == "TB":
                val = lb[j] in adj[lb[i]]
            elif t == "TC":
                val = lc[j] in adj[lc[i]]
            elif t == "S":
                val = lc[j] in adj[lb[i]]
            else:
                continue
            e.m.Add(v == int(val))
            nfix += 1
        info = {"mode": "fixlink", "graph": path, "level": level, "tri": (A, B, C),
                "delta": delta(adj, A, B, C), "fixed": nfix}
    s, status, dt = solve(e.m, a.time, a.workers, None)
    info.update({"status": status, "wall": round(dt, 1),
                 "nbool": len(e.vars) + len(e.gates)})
    if status in ("FEASIBLE", "OPTIMAL") and a.mode == "target":
        sol = {"|".join(map(str, key)): int(s.Value(v)) for key, v in e.vars.items()
               if key[0] in ("TB", "TC", "S", "EB", "EC", "AW")}
        if a.out:
            json.dump({"info": info, "sol": sol}, open(a.out, "w"))
    print(json.dumps(info), flush=True)


if __name__ == "__main__":
    main()
