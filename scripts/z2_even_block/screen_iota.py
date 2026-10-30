"""Screen of the anchor identity N = 2J - (tau + beta + beta mu + mu beta) on the controls.  EXPLORED.

  python3 -I screen_iota.py Q0_CTL.pkl [GRAPH ...]

At the anchor p = 2e, Y = points off E_e, W = far vertices avoiding E_e, Phi(z) = {x in Y :
{p, x} ~ z}, mu = mu_p, beta = the involution x -> nu~_p(x)' of note 29 (the cache's nu[p]),
tau = twin.  The identity (lambda/mu at the pairs ({p, x}, {p', y})) reads

  N(x, w) := #{z in W : x in Phi(z), w in Phi(tz)} = 2 - [w = tau x] - [w = beta x]
             - [w = beta mu x] - [w = mu beta x].

Prints per graph: identity failures, and the histogram of (kappa_e, f_e, block sizes), where
f_e = #{mu-edges {x, y}, y != x', with beta x = y} and |Fix(mu beta)| = 2 kappa_e + 2 f_e.
"""
import collections
import pickle
import sys


def anchor(c, e):
    m, X, idx, flip = c["m"], c["X"], c["idx"], c["flip"]
    p = 2 * e
    Y = [x for x in range(2 * m) if x // 2 != e]
    mu, beta = c["mu"][p], c["nu"][p]
    tau = {x: x ^ 1 for x in Y}
    W = [i for f, i in idx.items() if f[0] // 2 != e and f[1] // 2 != e]
    F = lambda x, y: idx[(min(x, y), max(x, y))]
    phi = {z: [x for x in Y if X[F(p, x)][z]] for z in W}
    fails = 0
    for x in Y:
        for w in Y:
            n = sum(1 for z in W if x in phi[z] and w in phi[flip[z]])
            rhs = 2 - (w == tau[x]) - (w == beta[x]) - (w == beta[mu[x]]) - (w == mu[beta[x]])
            fails += n != rhs
    adj = collections.defaultdict(set)
    for x in Y:
        for g in (tau, mu, beta):
            adj[x].add(g[x])
            adj[g[x]].add(x)
    seen, sizes = set(), []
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
        sizes.append(len(comp) // 2)
    kappa = sum(1 for s in sizes if s == 1)
    f = sum(1 for x in Y if mu[x] == beta[x] and mu[x] != x ^ 1) // 2
    return fails, kappa, f, tuple(sorted(sizes, reverse=True))


def main():
    C = pickle.load(open(sys.argv[1], "rb"))
    graphs = sys.argv[2:] or sorted({c["graph"] for c in C})
    for g in graphs:
        hist = collections.Counter()
        fails = 0
        for c in C:
            if c["graph"] != g:
                continue
            for e in range(c["m"]):
                fl, kappa, f, sizes = anchor(c, e)
                fails += fl
                hist[(kappa, f, sizes)] += 1
        print(f"{g}: identity failures {fails}")
        for key, n in sorted(hist.items()):
            print(f"   kappa={key[0]} f={key[1]} blocks={key[2]}: {n}")


if __name__ == "__main__":
    main()
