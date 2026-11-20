"""Screen the identities used by the two-anchor system.  EXPLORED.

  python3 -I screen_kdeg2.py Q0_CTL.pkl

On every control involution in the cache (363 expected):

  CROSS   z in Phi_p(v) iff p in Phi_z(v), for v avoiding both edges.  k-general.
  FARDEG  each far vertex has k - 2 far neighbours.  k-general.
  LAMBDA  two far vertices have 1 common neighbour if adjacent, else 2,
          counting far common neighbours plus the shared point in N.  k-general.
  C4      a far vertex that avoids edge i has 4 neighbours that meet edge i.
          This is |Phi| = 2 at each endpoint of the edge.  k-general.
  IE      neighbours also avoiding edges 0, 1 and 2 equal
          (k - 2) - (c0 + c1 + c2) + (n01 + n02 + n12),
          with n012 = 0.  Counting identity.
  FLIP    X(v, {3,4}) = [5 in Phi_2(flip v)] when both sides are defined.
          Flip invariance plus the definition of Phi.  k-general.
  S1      if {i,j} is kind 2 and the orbit avoids both edges, the vertex has
          exactly 1 neighbour among the four vertices over {i,j}.
          k = 14.  Must fail on the m = 11 controls.

Nothing is written to the repo.  The cache is read-only.
"""
import collections
import pickle
import sys

import numpy as np

CTL = pickle.load(open(sys.argv[1], "rb"))
TALLY = collections.Counter()


def screen(c):
    m = c["m"]
    k = 2 * m
    NE = c["NE"]
    X = np.asarray(c["X"], dtype=np.int64)
    phi = c["phi"]
    flip = c["flip"]
    n = len(NE)
    edges = [(p // 2, q // 2) for p, q in NE]
    idx = {tuple(sorted(pq)): i for i, pq in enumerate(NE)}

    deg = X.sum(1)
    TALLY["FARDEG ok" if np.all(deg == k - 2) else "FARDEG FAIL"] += 1
    if not np.all(deg == k - 2):
        TALLY["FARDEG bad controls"] += 1

    # shared point in N: 1 if the pairs meet, else 0
    share = np.zeros((n, n), dtype=np.int64)
    for i, (p, q) in enumerate(NE):
        s = {p, q}
        for j in range(i + 1, n):
            r, t = NE[j]
            if s & {r, t}:
                share[i, j] = share[j, i] = 1
    common = X @ X + share
    lam_bad = mu_bad = 0
    lam_n = mu_n = 0
    adj = X == 1
    iu = np.triu_indices(n, 1)
    adj_u = adj[iu]
    com_u = common[iu]
    lam_n = int(adj_u.sum())
    mu_n = int((~adj_u).sum())
    lam_bad = int((com_u[adj_u] != 1).sum())
    mu_bad = int((com_u[~adj_u] != 2).sum())
    TALLY["LAMBDA instances"] += lam_n
    TALLY["LAMBDA failures"] += lam_bad
    TALLY["MU instances"] += mu_n
    TALLY["MU failures"] += mu_bad

    # CROSS
    cross_n = cross_bad = 0
    for p in range(k):
        ep = p // 2
        for z in range(p + 1, k):
            if z // 2 == ep:
                continue
            ez = z // 2
            for vi, (e1, e2) in enumerate(edges):
                if e1 == ep or e2 == ep or e1 == ez or e2 == ez:
                    continue
                if vi not in phi[p] or vi not in phi[z]:
                    cross_bad += 1
                    cross_n += 1
                    continue
                left = z in phi[p][vi]
                right = p in phi[z][vi]
                cross_n += 1
                if left != right:
                    cross_bad += 1
    TALLY["CROSS instances"] += cross_n
    TALLY["CROSS failures"] += cross_bad

    # C4 and the inclusion-exclusion degree on vertices avoiding 0, 1, 2
    c4_n = c4_bad = 0
    ie_n = ie_bad = 0
    trip_bad = 0
    if m >= 3:
        for vi, (e1, e2) in enumerate(edges):
            base = {e1, e2}
            nbrs = np.flatnonzero(X[vi])
            for i in range(m):
                if i in base:
                    continue
                c_i = 0
                for j in nbrs:
                    f1, f2 = edges[j]
                    if i == f1 or i == f2:
                        c_i += 1
                c4_n += 1
                if c_i != 4:
                    c4_bad += 1
            if m >= 4 and base.isdisjoint({0, 1, 2}):
                def count_edge(i):
                    return sum(1 for j in nbrs if i in edges[j])

                def count_pair(i, j):
                    want = {i, j}
                    return sum(1 for t in nbrs if set(edges[t]) == want)

                def count_triple():
                    return sum(1 for t in nbrs if {0, 1, 2} <= set(edges[t]))

                c0, c1, c2 = count_edge(0), count_edge(1), count_edge(2)
                n01, n02, n12 = count_pair(0, 1), count_pair(0, 2), count_pair(1, 2)
                n012 = count_triple()
                din = sum(1 for t in nbrs if set(edges[t]).isdisjoint({0, 1, 2}))
                formula = (k - 2) - (c0 + c1 + c2 - n01 - n02 - n12 + n012)
                ie_n += 1
                if din != formula:
                    ie_bad += 1
                if n012:
                    trip_bad += 1
    TALLY["C4 instances"] += c4_n
    TALLY["C4 failures"] += c4_bad
    TALLY["IE instances"] += ie_n
    TALLY["IE failures"] += ie_bad
    TALLY["triple-meet failures"] += trip_bad

    # FLIP link: X(v,{3,4}) == 5 in Phi_2(flip v)
    if m >= 3:
        w = idx.get((3, 4))
        wflip = idx.get((2, 5))
        if w is None or wflip is None:
            TALLY["FLIP missing vertex"] += 1
        else:
            fn = fb = 0
            for vi in range(n):
                e1, e2 = edges[vi]
                if 1 in (e1, e2):
                    continue
                fvi = flip[vi]
                if fvi not in phi[2]:
                    fb += 1
                    fn += 1
                    continue
                left = int(X[vi, w])
                right = int(5 in phi[2][fvi])
                fn += 1
                if left != right:
                    fb += 1
                if int(X[vi, w]) != int(X[fvi, wflip]):
                    fb += 0  # counted below
            # direct flip invariance on this one pair, all vertices
            mism = int(np.sum(X[:, w] != X[np.array(flip), wflip]))
            TALLY["FLIP-PHI instances"] += fn
            TALLY["FLIP-PHI failures"] += fb
            TALLY["FLIP-X failures"] += mism

    # S1, the k = 14 step.  Count, do not require success.
    K = set(tuple(sorted(p)) for p in c["K"])
    s1_n = s1_bad = 0
    for (i, j) in K:
        for vi, (e1, e2) in enumerate(edges):
            if min(NE[vi]) % 2 != 0:
                continue  # one representative per orbit; flip preserves the count
            if i in (e1, e2) or j in (e1, e2):
                continue
            want = {i, j}
            mass = sum(1 for t in np.flatnonzero(X[vi]) if set(edges[t]) == want)
            s1_n += 1
            if mass != 1:
                s1_bad += 1
    TALLY["S1 instances"] += s1_n
    TALLY["S1 failures"] += s1_bad
    TALLY[f"S1 failures at m={m}"] += s1_bad
    TALLY[f"controls m={m}"] += 1


def main():
    for c in CTL:
        screen(c)
    print(f"controls {len(CTL)}")
    for key in sorted(TALLY):
        print(f"{key}: {TALLY[key]}")


if __name__ == "__main__":
    main()
