"""Triangle-centred relaxation of srg(n, k, 1, 2), with no involution.

Fix a triangle D = {A, B, C}.  Z = {0..k-3} labels the three link parts
X_A = {a_z}, X_B = {b_z}, X_C = {c_z} so that f_AB = f_AC = identity (a_z ~ b_z,
a_z ~ c_z) and tau_A is the standard matching z ~ z xor 1.  The far set W is
identified with the non-edges alpha = {z, y} of tau_A: w_alpha ~ a_z iff z in alpha
(note 48 section 4).  These choices are without loss of generality.

Free variables: TB, TC (the matchings tau_B, tau_C), S (b_y ~ c_x), EB, EC (W to
X_B, X_C) and, at level 2, AW (W to W).

Level 1: every lambda/mu equation for pairs inside D u X, the bound <= 2 for pairs
(x, w), and degrees of D u X.  Level 2: every lambda/mu equation for every pair that
is not inside W, and every degree.  Pairs inside W are never constrained (except
degree), so level 2 is a relaxation of the full graph.

Options: --delta0 forbids a grid through D (no common edge of tau_A, tau_B, tau_C
whose two ends are both fixed by sigma).  --gridctl forces the grid
{0,1} through D and a far vertex w with no neighbour in it (S1 says this is
impossible at k = 14; Gate 0 negative control).
"""
import argparse
import itertools
import json
import sys

try:
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF, IDPool
except ImportError:  # CP-SAT venv: only the adjacency logic is reused
    CardEnc = EncType = CNF = IDPool = None


class TriangleEnc:
    def __init__(self, k, level):
        assert k % 2 == 0 and k >= 4
        self.k, self.level = k, level
        self.Z = Z = k - 2
        self.alphas = [(z, y) for z in range(Z) for y in range(z + 1, Z) if y != (z ^ 1)]
        self.nW = len(self.alphas)
        self.n = 3 + 3 * Z + self.nW
        assert self.n == (2 + k * k) // 2
        self.pool = IDPool() if IDPool else None
        self.cnf = CNF() if CNF else None
        self.gates = {}

    # vertex helpers
    def kind(self, v):
        Z = self.Z
        if v < 3:
            return ("D", v)
        v -= 3
        if v < Z:
            return ("a", v)
        if v < 2 * Z:
            return ("b", v - Z)
        if v < 3 * Z:
            return ("c", v - 2 * Z)
        return ("w", v - 3 * Z)

    def var(self, *key):
        return self.pool.id(key)

    def adj(self, u, v):
        """True, False, or a DIMACS literal."""
        if u == v:
            return False
        (tu, iu), (tv, iv) = self.kind(u), self.kind(v)
        order = "Dabcw"
        if order.index(tu) > order.index(tv) or (tu == tv and iu > iv):
            (tu, iu), (tv, iv) = (tv, iv), (tu, iu)
        if tu == "D":
            if tv == "D":
                return True
            return {"a": 0, "b": 1, "c": 2}.get(tv) == iu
        if tu == "a":
            if tv == "a":
                return iv == (iu ^ 1)
            if tv in "bc":
                return iu == iv
            return iu in self.alphas[iv]
        if tu == "b":
            if tv == "b":
                return self.var("TB", iu, iv)
            if tv == "c":
                return self.var("S", iu, iv)
            return self.var("EB", iv, iu)
        if tu == "c":
            if tv == "c":
                return self.var("TC", iu, iv)
            return self.var("EC", iv, iu)
        # w - w
        if self.level < 2:
            return None
        return self.var("AW", iu, iv)

    def AND(self, l1, l2):
        key = (min(l1, l2), max(l1, l2))
        if key in self.gates:
            return self.gates[key]
        g = self.var("G", *key)
        self.gates[key] = g
        self.cnf.extend([[-g, l1], [-g, l2], [g, -l1, -l2]])
        return g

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

    def card(self, lits, const, lo, hi):
        """lo <= const + sum(lits) <= hi."""
        lo -= const
        hi -= const
        if lo > len(lits) or hi < 0:
            self.cnf.append([])  # infeasible
            return
        lo = max(lo, 0)
        hi = min(hi, len(lits))
        if not lits:
            return
        et = EncType.seqcounter if hi <= 3 else EncType.totalizer
        if lo == hi:
            enc = CardEnc.equals(lits, bound=lo, vpool=self.pool, encoding=et)
            self.cnf.extend(enc.clauses)
            return
        if hi < len(lits):
            self.cnf.extend(CardEnc.atmost(lits, bound=hi, vpool=self.pool,
                                           encoding=et).clauses)
        if lo > 0:
            self.cnf.extend(CardEnc.atleast(lits, bound=lo, vpool=self.pool,
                                            encoding=et).clauses)

    def isW(self, v):
        return v >= 3 + 3 * self.Z

    def build(self):
        n, k = self.n, self.k
        # touch the free variables in a fixed order so numbering is stable
        for u in range(n):
            for v in range(u + 1, n):
                self.adj(u, v)
        # degrees
        for u in range(n):
            if self.isW(u) and self.level < 2:
                continue
            lits, const = [], 0
            for v in range(n):
                a = self.adj(u, v)
                if a is True:
                    const += 1
                elif a not in (False, None):
                    lits.append(a)
            self.card(lits, const, k, k)
        # lambda / mu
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
                # sum + adj(u,v) == 2
                if auv is True:
                    const += 1
                elif auv is not False:
                    lits.append(auv)
                if unknown:
                    self.card(lits, const, 0, 2)
                else:
                    self.card(lits, const, 2, 2)
        return self

    def grid_lits(self, i):
        z, y = 2 * i, 2 * i + 1
        return [self.var("TB", z, y), self.var("TC", z, y), self.var("S", z, z), self.var("S", y, y)]

    def add_delta0(self):
        for i in range(self.Z // 2):
            self.cnf.append([-l for l in self.grid_lits(i)])

    def add_gridctl(self):
        for l in self.grid_lits(0):
            self.cnf.append([l])
        # a far vertex over X_A avoiding {0,1}: alpha = (2,4)
        a = self.alphas.index((2, 4))
        for y in (0, 1):
            self.cnf.append([-self.var("EB", a, y)])
            self.cnf.append([-self.var("EC", a, y)])

    def add_tauB(self, parts):
        """Canonical tau_B for the cycle type `parts` of tau_A tau_B (a partition of Z/2).

        Each part j covers j consecutive tau_A edges {2i, 2i+1}; tau_B pairs 2i+1 with
        2(i+1) inside the part and closes the cycle (j = 1: tau_B = tau_A on that edge).
        Every fixed-point-free involution is conjugate to exactly one of these under the
        centraliser of tau_A, which preserves all fixed parts of the encoding."""
        assert sum(parts) == self.Z // 2
        mate = {}
        i0 = 0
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
                v = self.var("TB", y, x)
                self.cnf.append([v] if mate[y] == x else [-v])
        return mate

    def free_vars(self):
        return {key: vid for key, vid in self.pool.obj2id.items() if key[0] in ("TB", "TC", "S", "EB", "EC", "AW")}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, default=14)
    ap.add_argument("--level", type=int, default=2)
    ap.add_argument("--delta0", action="store_true")
    ap.add_argument("--gridctl", action="store_true")
    ap.add_argument("--tauB", default="", help="partition of Z/2, e.g. 3,2,1")
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    e = TriangleEnc(args.k, args.level).build()
    if args.delta0:
        e.add_delta0()
    if args.gridctl:
        e.add_gridctl()
    if args.tauB:
        e.add_tauB([int(x) for x in args.tauB.split(",")])
    e.cnf.to_file(args.out)
    meta = {"k": args.k, "level": args.level, "tauB": args.tauB, "delta0": args.delta0, "gridctl": args.gridctl,
            "nv": e.pool.top, "clauses": len(e.cnf.clauses),
            "free": {"|".join(map(str, key)): vid for key, vid in e.free_vars().items()}}
    with open(args.out + ".json", "w") as f:
        json.dump(meta, f)
    print(json.dumps({k: v for k, v in meta.items() if k != "free"}))


if __name__ == "__main__":
    main()
