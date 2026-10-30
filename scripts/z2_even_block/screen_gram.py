"""Screen of the transversal count on Gamma_T (note 37 §4).  EXPLORED.

  python3 -I screen_gram.py Q0_CTL.pkl

At the anchor p = 2e, for every block T (and for the union of all blocks) and for transversals D
of the twin pairs of P_T, S_D = D + {{p, y} : y in P_T} is a transversal of the t-orbits of
Gamma_T.  CTC of note 23 §1.2 gives, for every D,

  sum_{w in W} n_w^2 = 3(k - 2)b + 13b^2 - 19b,   n_w = |w & D| + |Phi(w) & P_T|,  b = |T|.

Also checked: G({p, y}, {p', y'}) = #{w in W : w ~ {p, y}, w ~ {p', y'}} = 2 - 2[mu y = beta y].
Prints the failures per graph (both checks are k-general).
"""
import collections
import itertools
import pickle
import random
import sys


def blocks(Y, tau, mu, beta):
    adj = collections.defaultdict(set)
    for x in Y:
        for g in (tau, mu, beta):
            adj[x].add(g[x])
            adj[g[x]].add(x)
    seen, out = set(), []
    for x in Y:
        if x in seen:
            continue
        comp, stack = set(), [x]
        while stack:
            u = stack.pop()
            if u not in comp:
                comp.add(u)
                stack.extend(adj[u] - comp)
        seen |= comp
        out.append(sorted(comp))
    return out


def anchor(c, e, rng):
    m, X, idx, flip = c["m"], c["X"], c["idx"], c["flip"]
    k = 2 * m
    p, q = 2 * e, 2 * e + 1
    Y = [x for x in range(2 * m) if x // 2 != e]
    mu, beta = c["mu"][p], c["nu"][p]
    tau = {x: x ^ 1 for x in Y}
    F = lambda x, y: idx[(min(x, y), max(x, y))]
    base = {i: set(f) for f, i in idx.items()}
    W = [i for i, f in base.items() if not f & {p, q}]
    phi = {w: {x for x in Y if X[F(p, x)][w]} for w in W}
    fails = collections.Counter()
    for y in Y:
        g = sum(1 for w in W if X[F(p, y)][w] and X[F(q, y ^ 1)][w])
        fails["G"] += g != 2 - 2 * (mu[y] == beta[y])
    bl = blocks(Y, tau, mu, beta)
    for PT in bl + [Y]:
        b = len(PT) // 2
        pairs = [(x, x ^ 1) for x in PT if x % 2 == 0]
        Ds = list(itertools.product((0, 1), repeat=b))
        if len(Ds) > 64:
            Ds = rng.sample(Ds, 64)
        rhs = 3 * (k - 2) * b + 13 * b * b - 19 * b
        PTs = set(PT)
        for bits in Ds:
            D = {pr[s] for pr, s in zip(pairs, bits)}
            Q = sum((len(base[w] & D) + len(phi[w] & PTs)) ** 2 for w in W)
            fails["Q"] += Q != rhs
            fails["checks"] += 1
    return fails, tuple(sorted((len(B) // 2 for B in bl), reverse=True))


def main():
    C = pickle.load(open(sys.argv[1], "rb"))
    rng = random.Random(37)
    tot = collections.defaultdict(collections.Counter)
    pats = collections.defaultdict(collections.Counter)
    for c in C:
        for e in range(c["m"]):
            f, pat = anchor(c, e, rng)
            tot[c["graph"]].update(f)
            pats[c["graph"]][pat] += 1
    for g in sorted(tot):
        t = tot[g]
        print(f"{g}: Q failures {t['Q']} of {t['checks']} transversals, G failures {t['G']}; "
              f"patterns {dict(pats[g])}")


if __name__ == "__main__":
    main()
