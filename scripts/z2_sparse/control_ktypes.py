"""K-type (kind-2 graph on the m matching edges of N(a)) of every control involution.  EXPLORED.

Kind 2 of the edge-pair {i, j}: the nine vertices L_i, L_j, {x, y} form a K3xK3 grid through a
(note 22 §1.2), i.e. {x,y} ~ {x,y'} and {x,y} ~ {x',y} for all x in edge i, y in edge j.
Cross-checked against a(i,j) = a(j,i) = 1 read from the stars (mu_p twin on edge j).
Usage: python3 -I control_ktypes.py Q0_CTL.pkl
"""
import collections
import itertools
import pickle
import sys


def ktype(c):
    m, NE, idx, X = c["m"], c["NE"], c["idx"], c["X"]
    mu = c["mu"]

    def adj(u, v):
        return X[u][v] == 1

    def far(x, y):
        return idx[(min(x, y), max(x, y))]

    K = set()
    for i, j in itertools.combinations(range(m), 2):
        g = all(adj(far(x, y), far(x, y ^ 1)) and adj(far(x, y), far(x ^ 1, y))
                for x in (2 * i, 2 * i + 1) for y in (2 * j, 2 * j + 1))
        s = mu[2 * i][2 * j] == 2 * j + 1 and mu[2 * j][2 * i] == 2 * i + 1
        assert g == s, (c["graph"], i, j, g, s)
        if g:
            K.add((i, j))
    return K


def shape(K, m):
    deg = collections.Counter()
    for i, j in K:
        deg[i] += 1
        deg[j] += 1
    adjl = collections.defaultdict(set)
    for i, j in K:
        adjl[i].add(j)
        adjl[j].add(i)
    seen, comps = set(), []
    for v in range(m):
        if v in seen or v not in adjl:
            continue
        stack, comp = [v], set()
        while stack:
            u = stack.pop()
            if u in comp:
                continue
            comp.add(u)
            stack.extend(adjl[u] - comp)
        seen |= comp
        ne = sum(1 for e in K if e[0] in comp)
        comps.append((len(comp), ne))
    return max(deg.values(), default=0), tuple(sorted(comps))


def main():
    ctl = pickle.load(open(sys.argv[1], "rb"))
    tab = collections.Counter()
    for c in ctl:
        K = ktype(c)
        md, comps = shape(K, c["m"])
        tab[(c["graph"], c["m"], len(K), md, comps)] += 1
    print("graph m |K| maxdeg components(vertices,edges) : count")
    for key in sorted(tab, key=str):
        print(*key, ":", tab[key])
    print("total", sum(tab.values()))


if __name__ == "__main__":
    main()
