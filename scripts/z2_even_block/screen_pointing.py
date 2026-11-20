"""Screen for note 37 §4.3: the sets P at a (5,1) anchor.  EXPLORED.

  python3 -I screen_pointing.py

T = five twin pairs (i, 0), (i, 1).  P takes one cross pair from each of the 20 tau-orbits of cross
pairs: {(i,u),(j,u)} from the same-parity orbit of {i, j}, {(i,v),(j,1-v)} from the other.  Counts
the P with |P & E(D)| = 5 for all 32 transversals D (the count (*) of note 37), checks that the
point choices at each pointed end are balanced, and prints the in-degree types of the pointing.
"""
import itertools
import numpy as np

pairs = list(itertools.combinations(range(5), 2))
S = np.array(list(itertools.product((0, 1), repeat=5)))            # 32 transversals
cfg = np.arange(1 << 20, dtype=np.int64)
bits = (cfg[:, None] >> np.arange(20)) & 1                          # u_ij = bits[2k], v_ij = bits[2k+1]
ok = np.ones(len(cfg), dtype=bool)
for s in S:
    cnt = np.zeros(len(cfg), dtype=np.int64)
    for k, (i, j) in enumerate(pairs):
        u, v = bits[:, 2 * k], bits[:, 2 * k + 1]
        cnt += ((s[i] == u) & (s[j] == u)).astype(int) + ((s[i] == v) & (s[j] == 1 - v)).astype(int)
    ok &= cnt == 5
good = cfg[ok]
print("P with |P ∩ E(D)| = 5 for all 32 transversals:", len(good))
# pointing description: pair k points to i if u == v (P = {eps_i = u}), to j if u != v (P = {eps_j = ...})
indeg = {}
for c in good:
    b = (c >> np.arange(20)) & 1
    d = [0] * 5
    sgn = [0] * 5
    for k, (i, j) in enumerate(pairs):
        u, v = b[2 * k], b[2 * k + 1]
        if u == v:
            d[i] += 1; sgn[i] += 1 if u == 0 else -1
        else:
            d[j] += 1; sgn[j] += 1 if u == 0 else -1
    assert all(x == 0 for x in sgn), (c, d, sgn)
    key = tuple(sorted(d, reverse=True))
    indeg[key] = indeg.get(key, 0) + 1
print("in-degree types:", indeg)
