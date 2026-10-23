"""Cache of the 363 control involutions (Paley(9) 9, BvLS 243, Gamma' 3, Gamma3 27, Gamma4 81) in the
conventions of scripts/z2_nontwin_controls.py.  EXPLORED (finite checks, k = 4 and k = 22).

  python3 -I ctl.py REPO build      -> ctl_cache.pkl (Q, S, X, NE, rep, flip, mu, nu, kinds, d)
  import ctl; C = ctl.load()        -> list of dicts
"""
import os
import pickle
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(HERE, "ctl_cache.pkl")


def build(repo):
    sys.path.insert(0, os.path.join(repo, "scripts"))
    import z2_nontwin_controls as nc
    d = os.path.join(repo, "data", "controls")
    data = nc.all_involutions(d)
    adj9 = nc.paley9()
    inv9 = [(a, s, True) for a in range(9) for s in nc.stabilizer(adj9, a)[0]
            if [x for x in range(9) if s[x] == x] == [a] and all(s[s[x]] == x for x in range(9))
            and all(s[p] == next(iter(adj9[p] & adj9[a])) for p in adj9[a])]
    data["Paley9"] = (adj9, [], inv9, [])
    out = []
    for name in ("Paley9", "BvLS", "Gamma'", "Gamma3", "Gamma4"):
        adj, gens, res, info = data[name]
        tw = [(a, t) for a, t, ty in res if ty]
        for a, t in tw:
            q = nc.quotient(adj, a, t)
            mu, nu = nc.star_maps(q)
            nc.check_maps(mu, nu, q["d"]["m"])
            kinds, sigs = nc.row_kinds(q)
            out.append(dict(graph=name, a=a, Q=q["Q"], S=q["S"], X=q["X"], NE=q["NE"], rep=q["rep"],
                            flip=q["flip"], d=q["d"], mu=mu, nu=nu, kinds=kinds))
        print(name, len(tw), flush=True)
    pickle.dump(out, open(CACHE, "wb"))
    print("wrote", CACHE, len(out))


def load():
    return pickle.load(open(CACHE, "rb"))


def enrich(c):
    """Derived data: base of each orbit (frozenset of edges), mate, partner, bits a[i][j]."""
    d = c["d"]
    m, no = d["m"], d["no"]
    reps = [c["NE"][r] for r in c["rep"]]
    base = [frozenset((p // 2, q // 2)) for p, q in reps]
    mate = [next(w for w in range(no) if w != o and base[w] == base[o]) for o in range(no)]
    Q = c["Q"]
    partner = [Q[o].index(2) for o in range(no)]
    mu = c["mu"]
    a = [[None if i == j else int(mu[2 * i][2 * j] == 2 * j + 1) for j in range(m)] for i in range(m)]
    c.update(m=m, no=no, reps=reps, base=base, mate=mate, partner=partner, bits=a)
    return c


if __name__ == "__main__":
    if sys.argv[2] == "build":
        build(sys.argv[1])
