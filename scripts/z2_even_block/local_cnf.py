"""Exact local CNF systems for the even-block law (prompt 31, note 37).  EXPLORED.

Points 0..2m-1 of N(a), matching edge E_i = {2i, 2i+1}, twin z' = z ^ 1, k = 2m.  Far vertices
are the pairs {x, y} of points on different edges, and t maps {x, y} to {x', y'}.  The unknowns
are the far-far adjacency bits X(v, w), one variable per t-orbit of pairs, with X(v, tv) = 0
(alpha1_eq_14).  Variable 1 is the constant TRUE; clause() simplifies it away, so it never
appears in the written CNF.  The stars mu_p, nu_p are not drawn: they are
X bits like the others.

Families (k-general unless marked):
  PT       point z, far v:  #{w in star(z), w != v : w ~ v} = 2 - [z in v] - [z' in v].
           Contains |Phi_p(v)| = 2, the star matchings, Step B and the A_W exact cover
           (note 22 §3.4).
  LM S     far v, w in S:  #{u far : u ~ v, u ~ w} + X(v, w) = 2 - |v & w|.
  LMX S T  the same for v in S, w in T.
  DEG      far degree k - 2 (implied by PT; redundant).
  P2 z     degree-2 consequences of PT at the point z (implied; redundant): for far v with
           d = 2, exactly one product X(w1, v) X(w2, v), w1, w2 in star(z), is 1 (P2E), and
           X(w1, v) = sum of the products with w1 (P2L) (note 22's option rows).
  G i j    {i, j} of kind 2: a far vertex outside the grid L_i u L_j u {cells} sees at most one
           cell {x, y}, x in E_i, y in E_j (G1, note 22 §1.1).  G3: the number of far vertices
           avoiding E_i u E_j that see no cell is (k-4)(k-14)/2, so at k = 14 each sees exactly
           one (S1, Z2Q0Deg3.sB_oneK).
  K        kind2(i, j) = X({2i,2j},{2i,2j+1}) & X({2i,2j},{2i+1,2j})  (note 22 §2.2).
  BLK e    k = 14 only (Z2BlockUnion.noBlockUnion3): at the point 2e no 3 of the other edges
           form a union of blocks, i.e. each 3-set has a mu- or nu-link to its complement.

Usage:
  python3 -I local_cnf.py OUT_STEM M FAMILIES KSPEC
FAMILIES  comma list: PT, DEG, P2:z, LM:e (star of E_e), LMX:e:f, G:i:j, BLK:e
KSPEC     comma list of i-j (kind 2) and !i-j (not kind 2)
Writes OUT_STEM.cnf and OUT_STEM.tags.json (family label of every clause).
"""
import itertools
import json
import sys


class Builder:
    def __init__(self, m, val=None):
        self.m, self.k = m, 2 * m
        self.far = [(x, y) for x in range(2 * m) for y in range(x + 1, 2 * m) if x // 2 != y // 2]
        self.fidx = {f: i for i, f in enumerate(self.far)}
        self.n = len(self.far)
        self.tf = [self.fidx[tuple(sorted((x ^ 1, y ^ 1)))] for x, y in self.far]
        self.star = [[i for i, f in enumerate(self.far) if z in f] for z in range(2 * m)]
        self.nv = 1
        self.xv = {}
        self.orbit_of = {}
        for v in range(self.n):
            for w in range(v + 1, self.n):
                if w == self.tf[v]:
                    continue
                key = min((v, w), tuple(sorted((self.tf[v], self.tf[w]))))
                if key not in self.orbit_of:
                    self.nv += 1
                    self.orbit_of[key] = self.nv
                self.xv[(v, w)] = self.orbit_of[key]
        self.nx = self.nv
        self.val = val
        self.cls, self.ctag = [], []
        self.tags, self.tid = [], {}
        self.viol = {}
        self.ands = {}
        self.done = set()
        self.cur = None

    # ------------------------------------------------------------ basics
    def F(self, x, y):
        return self.fidx[(min(x, y), max(x, y))]

    def X(self, v, w):
        a, b = min(v, w), max(v, w)
        if a == b:
            raise ValueError("X(v, v)")
        if b == self.tf[a]:
            return -1
        return self.xv[(a, b)]

    def new(self, value=None):
        self.nv += 1
        if self.val is not None:
            self.val[self.nv] = value
        return self.nv

    def lv(self, l):
        return self.val[l] if l > 0 else not self.val[-l]

    def clause(self, lits, tag=None):
        tag = tag or self.cur
        out = []
        for l in lits:
            if l == 1:
                return
            if l != -1:
                out.append(l)
        if self.val is not None:
            if not any(self.lv(l) for l in out):
                self.viol[tag] = self.viol.get(tag, 0) + 1
            return
        if tag not in self.tid:
            self.tid[tag] = len(self.tags)
            self.tags.append(tag)
        self.cls.append(out)
        self.ctag.append(self.tid[tag])

    def and_(self, a, b):
        if a == -1 or b == -1:
            return -1
        if a == 1:
            return b
        if b == 1:
            return a
        key = (min(a, b), max(a, b))
        if key in self.ands:
            return self.ands[key]
        y = self.new(None if self.val is None else (self.lv(a) and self.lv(b)))
        self.clause([-y, a])
        self.clause([-y, b])
        self.clause([y, -a, -b])
        self.ands[key] = y
        return y

    def exactly(self, lits, d):
        lits = [l for l in lits if l != -1]
        d -= sum(1 for l in lits if l == 1)
        lits = [l for l in lits if l != 1]
        n = len(lits)
        if d < 0 or d > n:
            self.clause([])
            return
        if d == 0:
            for l in lits:
                self.clause([-l])
            return
        if n <= 13 and d <= 2:
            for sub in itertools.combinations(lits, d + 1):
                self.clause([-l for l in sub])
            for sub in itertools.combinations(lits, n - d + 1):
                self.clause(list(sub))
            return
        # sequential counter, both directions: s[j] after input i = [#true among first i >= j]
        prev = [1] + [-1] * d
        cnt = 0
        for i, x in enumerate(lits):
            if self.val is not None:
                cnt += self.lv(x)
            self.clause([-x, -prev[d]])
            cur = [1]
            for j in range(1, d + 1):
                if i + 1 < j:
                    cur.append(-1)
                    continue
                s = self.new(None if self.val is None else cnt >= j)
                self.clause([s, -prev[j]])
                self.clause([s, -x, -prev[j - 1]])
                self.clause([-s, prev[j], x])
                self.clause([-s, prev[j], prev[j - 1]])
                cur.append(s)
            prev = cur
        self.clause([prev[d]])

    # ------------------------------------------------------------ families
    def pt(self):
        for z in range(0, 2 * self.m, 2):
            for v in range(self.n):
                x, y = self.far[v]
                d = 2 - (z in (x, y)) - ((z ^ 1) in (x, y))
                self.cur = f"PT {z} {v}"
                self.exactly([self.X(w, v) for w in self.star[z] if w != v], d)

    def p2(self, z):
        """Degree-2 consequences of PT at the point z, for the far v with d = 2.  P2E: exactly one
        pair {w1, w2} of star(z) has w1 ~ v ~ w2 (the orbit row of note 22, option o(v, pair)).
        P2L: X(w1, v) = #{w2 : w1 ~ v ~ w2} (X({z, x}, v) is the sum of the options containing
        x).  Both follow from PT and the AND definitions; they make the parity structure of the
        one-point system explicit."""
        for v in range(self.n):
            x, y = self.far[v]
            if {z, z ^ 1} & {x, y}:
                continue
            S = [w for w in self.star[z] if w != v]
            self.cur = f"P2E {z} {v}"
            prod = {}
            for w1, w2 in itertools.combinations(S, 2):
                prod[(w1, w2)] = prod[(w2, w1)] = self.and_(self.X(w1, v), self.X(w2, v))
            self.exactly([prod[(w1, w2)] for w1, w2 in itertools.combinations(S, 2)], 1)
            for w1 in S:
                self.cur = f"P2L {z} {v} {w1}"
                self.exactly([-self.X(w1, v)] + [prod[(w1, w2)] for w2 in S if w2 != w1], 1)

    def deg(self):
        for v in range(self.n):
            if self.tf[v] < v:
                continue
            self.cur = f"DEG {v}"
            self.exactly([self.X(v, w) for w in range(self.n) if w != v], self.k - 2)

    def lm_pair(self, v, w):
        key = min((min(v, w), max(v, w)), tuple(sorted((self.tf[v], self.tf[w]))))
        if key in self.done:
            return
        self.done.add(key)
        v, w = key
        c = len(set(self.far[v]) & set(self.far[w]))
        self.cur = f"LM {v} {w}"
        ys = [self.and_(self.X(u, v), self.X(u, w)) for u in range(self.n) if u not in (v, w)]
        self.exactly(ys + [self.X(v, w)], 2 - c)

    def edge_star(self, e):
        return sorted(set(self.star[2 * e]) | set(self.star[2 * e + 1]))

    def lm(self, e):
        S = self.edge_star(e)
        for v, w in itertools.combinations(S, 2):
            self.lm_pair(v, w)

    def lmx(self, e, f):
        for v in self.edge_star(e):
            for w in self.edge_star(f):
                if v != w:
                    self.lm_pair(v, w)

    def cells(self, i, j):
        return [self.F(x, y) for x in (2 * i, 2 * i + 1) for y in (2 * j, 2 * j + 1)]

    def grid(self, i, j, g3=True):
        cells = self.cells(i, j)
        Eij = {2 * i, 2 * i + 1, 2 * j, 2 * j + 1}
        zero = []
        for v in range(self.n):
            if v in cells or self.tf[v] < v:
                continue
            lits = [self.X(v, c) for c in cells]
            meet = len(set(self.far[v]) & Eij)
            if meet:
                self.cur = f"G1 {i}{j} {v}"
                for l in lits:
                    self.clause([-l])
                continue
            if g3 and self.k == 14:
                self.cur = f"G3 {i}{j} {v}"
                self.exactly(lits, 1)
                continue
            self.cur = f"G1 {i}{j} {v}"
            self.exactly(lits + [self.new_or(lits)], 1)
            zero.append(-self.ors[tuple(lits)])
        if g3 and self.k != 14:
            self.cur = f"G3 {i}{j}"
            self.exactly(zero, (self.k - 4) * (self.k - 14) // 4)

    def new_or(self, lits):
        """Literal for NOT(OR lits); defined both ways."""
        if not hasattr(self, "ors"):
            self.ors = {}
        o = self.new(None if self.val is None else any(self.lv(l) for l in lits))
        for l in lits:
            self.clause([o, -l])
        self.clause([-o] + lits)
        self.ors[tuple(lits)] = o
        return -o

    def kind2_lits(self, i, j):
        A = self.X(self.F(2 * i, 2 * j), self.F(2 * i, 2 * j + 1))
        B = self.X(self.F(2 * i, 2 * j), self.F(2 * i + 1, 2 * j))
        return A, B

    def kspec(self, spec):
        for tok in [t for t in spec.split(",") if t]:
            neg = tok.startswith("!")
            i, j = map(int, tok.lstrip("!").split("-"))
            A, B = self.kind2_lits(i, j)
            self.cur = f"K {tok}"
            if neg:
                self.clause([-A, -B])
            else:
                self.clause([A])
                self.clause([B])

    def link(self, p, g, h):
        """Literals whose OR says mu_p or nu_p maps a point of E_g into E_h."""
        q = p ^ 1
        out = []
        for x in (2 * g, 2 * g + 1):
            for y in (2 * h, 2 * h + 1):
                out.append(self.X(self.F(p, x), self.F(p, y)))
                out.append(self.X(self.F(p, x), self.F(q, y)))
        return out

    def blk(self, e):
        p = 2 * e
        others = [g for g in range(self.m) if g != e]
        for T in itertools.combinations(others, 3):
            if others[0] not in T:
                continue
            self.cur = f"BLK {e} {''.join(map(str, T))}"
            rest = [h for h in others if h not in T]
            self.clause([l for g in T for h in rest for l in self.link(p, g, h)])

    def build(self, fams):
        for fam in [f for f in fams.split(",") if f]:
            parts = fam.split(":")
            name, args = parts[0], list(map(int, parts[1:]))
            if name == "PT":
                self.pt()
            elif name == "DEG":
                self.deg()
            elif name == "P2":
                self.p2(*args)
            elif name == "LM":
                self.lm(*args)
            elif name == "LMX":
                self.lmx(*args)
            elif name == "G":
                self.grid(*args)
            elif name == "BLK":
                self.blk(*args)
            else:
                raise ValueError(fam)

    def write(self, stem, meta):
        with open(stem + ".cnf", "w") as fh:
            fh.write(f"c {json.dumps(meta)}\n")
            fh.write(f"p cnf {self.nv} {len(self.cls)}\n")
            for c in self.cls:
                fh.write(" ".join(map(str, c)) + " 0\n")
        with open(stem + ".tags.json", "w") as fh:
            json.dump({"meta": meta, "nx": self.nx, "tags": self.tags, "ctag": self.ctag}, fh)


def main():
    stem, m, fams, kspec = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
    B = Builder(m)
    B.build(fams)
    B.kspec(kspec)
    meta = {"m": m, "fams": fams, "kspec": kspec, "nvars": B.nv, "nx": B.nx,
            "nclauses": len(B.cls), "nands": len(B.ands)}
    B.write(stem, meta)
    print(json.dumps(meta))


if __name__ == "__main__":
    main()
