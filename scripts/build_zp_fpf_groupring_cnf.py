#!/usr/bin/env python3
"""Group-ring CNF for srg(p*m, k, lam, mu) with a fixed-point-free automorphism of
prime order p (EXPLORED tooling; a refutation is not a Lean certificate).

Vertices (i, c), i in [0, m), c in Z_p, g(i, c) = (i, c + 1).  Adjacency is g-invariant:
(i, c) ~ (j, c + s) iff s in S_ij, with S_ji = -S_ij, 0 not in S_ii.  The srg equation
A^2 + (mu - lam) A = (k - mu) I + mu J becomes, for all i <= j and s in Z_p:
  sum_k #{u : u in S_ik, s - u in S_kj} + (mu - lam)[s in S_ij] = mu + (k - mu)[i = j, s = 0].
Row degree: sum_j |S_ij| = k.  Any solution gives the graph and conversely.

Symmetry breaking (optional, --gauge): shifting orbit j by a (relabel (j, c) -> (j, c + a))
maps S_0j to S_0j + a; choose a so that 0 is the smallest element of S_0j when nonempty.

Character cut (optional, --char-cut, srg(99,14,1,2) only): for every a != 0 the power g^a is
a fixed-point-free automorphism, so by CharInt.char_integrality (Lean, choice-free)
alpha1(g^a) = p * w_a with w_a = #{i : a in S_ii} satisfies p * w_a = 4 (mod 7).
The allowed values of w_a are enforced with an exact unary counter.

Usage: build_zp_fpf_groupring_cnf.py --p 11 --m 9 --k 14 --lam 1 --mu 2 [--gauge] [--char-cut] OUT.cnf
Every cardinality encoding uses one shared IDPool (fresh auxiliary variables).
"""
import argparse
import hashlib

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

FALSE = "F"


def restrict_count(pool, clauses, xs, allowed, tag):
    """Clauses forcing the number of true literals in xs to lie in `allowed`.
    Exact unary counter c(t, q) <-> (at least q of xs[:t] are true), fresh variables
    from `pool` keyed by `tag`."""
    n = len(xs)

    def c(t, q):
        if q == 0:
            return None      # constant true
        if q > t:
            return False     # constant false
        return pool.id(tag + (t, q))

    for t in range(1, n + 1):
        x = xs[t - 1]
        for q in range(1, t + 1):
            v, a, b = c(t, q), c(t - 1, q), c(t - 1, q - 1)
            # v <-> a or (b and x), with a possibly False and b possibly None (true)
            if a is not False:
                clauses.append([-a, v])
            if b is None:
                clauses.append([-x, v])
            elif b is not False:
                clauses.append([-b, -x, v])
            clauses.append([-v, x] + ([a] if a is not False else []))
            if b is not None:
                clauses.append([-v] + ([a] if a is not False else []) + ([b] if b is not False else []))
    for w in range(n + 1):
        if w in allowed:
            continue
        cl = []
        if w >= 1:
            cl.append(-c(n, w))
        if w + 1 <= n:
            cl.append(c(n, w + 1))
        clauses.append(cl)


def build(p, m, k, lam, mu, gauge, char_cut=False):
    pool = IDPool()
    clauses = []

    def lit(i, j, s):
        s %= p
        if i == j:
            if s == 0:
                return FALSE
            t = min(s, p - s)  # S_ii = -S_ii: one variable per pair {s, -s}
            return pool.id(("d", i, t))
        if i < j:
            return pool.id(("x", i, j, s))
        return pool.id(("x", j, i, (-s) % p))

    and_cache = {}

    def AND(a, b):
        if a == FALSE or b == FALSE:
            return FALSE
        if a == b:
            return a
        key = (min(a, b), max(a, b))
        if key not in and_cache:
            v = pool.id(("and",) + key)
            clauses.extend([[-v, a], [-v, b], [v, -a, -b]])
            and_cache[key] = v
        return and_cache[key]

    def exactly(lits, bound):
        lits = [l for l in lits if l != FALSE]
        if bound < 0 or bound > len(lits):
            clauses.append([])
            return
        if not lits:
            return
        enc = CardEnc.equals(lits=lits, bound=bound, vpool=pool, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)

    # degree
    for i in range(m):
        exactly([lit(i, j, s) for j in range(m) for s in range(p)], k)
    # srg equations
    for i in range(m):
        for j in range(i, m):
            for s in range(p):
                units = []
                for kk in range(m):
                    for u in range(p):
                        a = AND(lit(i, kk, u), lit(kk, j, s - u))
                        if a != FALSE:
                            units.append(a)
                lij = lit(i, j, s)
                if lij != FALSE:
                    for c in range(mu - lam):
                        q = pool.id(("copy", i, j, s, c))
                        clauses.extend([[-q, lij], [q, -lij]])
                        units.append(q)
                exactly(units, mu + (k - mu) * (1 if (i == j and s == 0) else 0))
    if gauge:
        for j in range(1, m):
            for s in range(1, p):
                # s in S_0j -> some element t < s in S_0j, unless 0 in S_0j; i.e. 0 is least:
                # if S_0j nonempty then 0 in S_0j.
                clauses.append([-lit(0, j, s), lit(0, j, 0)])
    if char_cut:
        allowed = [w for w in range(m + 1) if (p * w) % 7 == 4]
        for a in range(1, (p - 1) // 2 + 1):
            restrict_count(pool, clauses, [lit(i, i, a) for i in range(m)], allowed, ("cnt", a))
    return pool.top, clauses


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--p", type=int, required=True)
    ap.add_argument("--m", type=int, required=True)
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--lam", type=int, required=True)
    ap.add_argument("--mu", type=int, required=True)
    ap.add_argument("--gauge", action="store_true")
    ap.add_argument("--char-cut", action="store_true", dest="char_cut")
    ap.add_argument("out")
    a = ap.parse_args()
    nv, clauses = build(a.p, a.m, a.k, a.lam, a.mu, a.gauge, a.char_cut)
    with open(a.out, "w") as f:
        f.write(f"p cnf {nv} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")
    print(a.out, "vars", nv, "clauses", len(clauses),
          "sha256", hashlib.sha256(open(a.out, "rb").read()).hexdigest())


if __name__ == "__main__":
    main()
