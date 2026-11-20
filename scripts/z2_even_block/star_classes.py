"""Star classes at one anchor up to the stabilizer of K (prompt 31b section 1.1).  EXPLORED tool.

  python3 -I star_classes.py NFREE CONNECTED OUT.json

At the anchor edge e the star (mu, nu) is twin on every K-edge s of e (kind 2, BL2).  On the
NFREE other edges T it is a pair of perfect matchings of the 2 NFREE points of T with
  * no edge of T on which both are twin (otherwise that edge is a K-edge too);
  * if CONNECTED = 1: T is one block, i.e. the edge graph of mu u nu on T is connected.  At
    K-degree 1 (NFREE = 5) this is the pattern (5,1), forced by Z2BlockUnion.noBlockUnion3 and
    Z2BlockLaw.bl2 (PROVED (choice-free)); see note 36 section 3.1.
The stabilizer of K acts on these pairs through the signed permutations of T (permute the edges
of T, flip points inside edges), by simultaneous conjugation.  Flipping e or a K-edge acts as
flipping all of T or trivially, so it adds nothing.  Swapping mu and nu is not used: it is not
known to be a symmetry.

Points of T are labelled locally 0..2 NFREE - 1 (edge j = {2j, 2j+1}).  Output: one record per
class, the first pair of the orbit in enumeration order, with its orbit size.
"""
import itertools
import json
import sys

import numpy as np


def matchings(pts):
    if not pts:
        yield ()
        return
    a = pts[0]
    for i in range(1, len(pts)):
        b = pts[i]
        rest = pts[1:i] + pts[i + 1:]
        for m in matchings(rest):
            yield ((a, b),) + m


def as_map(pairs, n2):
    f = [0] * n2
    for a, b in pairs:
        f[a], f[b] = b, a
    return tuple(f)


def group(n):
    for perm in itertools.permutations(range(n)):
        for flips in itertools.product((0, 1), repeat=n):
            yield tuple(2 * perm[x // 2] + ((x & 1) ^ flips[x // 2]) for x in range(2 * n))


def connected(n, f, g):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for h in (f, g):
        for x in range(2 * n):
            a, b = find(x // 2), find(h[x] // 2)
            if a != b:
                parent[a] = b
    return len({find(i) for i in range(n)}) == 1


def main():
    n, conn, out = int(sys.argv[1]), sys.argv[2] == "1", sys.argv[3]
    n2 = 2 * n
    M = [as_map(p, n2) for p in matchings(list(range(n2)))]
    ix = {f: i for i, f in enumerate(M)}
    G = list(group(n))
    T = np.zeros((len(G), len(M)), dtype=np.int64)
    for gi, g in enumerate(G):
        for i, f in enumerate(M):
            h = [0] * n2
            for x in range(n2):
                h[g[x]] = g[f[x]]
            T[gi, i] = ix[tuple(h)]
    tm = [sum(1 << j for j in range(n) if f[2 * j] == 2 * j + 1) for f in M]
    nm = len(M)
    seen = np.zeros(nm * nm, dtype=bool)
    classes = []
    nfilt = 0
    for i in range(nm):
        for j in range(nm):
            if tm[i] & tm[j]:
                continue
            if conn and not connected(n, M[i], M[j]):
                continue
            nfilt += 1
            p = i * nm + j
            if seen[p]:
                continue
            orb = np.unique(T[:, i] * nm + T[:, j])
            seen[orb] = True
            classes.append({"mu": list(M[i]), "nu": list(M[j]), "orbit": int(len(orb))})
    tot = sum(c["orbit"] for c in classes)
    print(f"NFREE {n} connected {int(conn)}: matchings {nm}, pairs {nm * nm}, admissible {nfilt}, "
          f"group order {len(G)}, classes {len(classes)}, orbit sizes sum {tot} "
          f"({'=' if tot == nfilt else '!='} admissible)", flush=True)
    sizes = {}
    for c in classes:
        sizes[c["orbit"]] = sizes.get(c["orbit"], 0) + 1
    print(f"orbit-size histogram {dict(sorted(sizes.items()))}", flush=True)
    with open(out, "w") as fh:
        json.dump({"nfree": n, "connected": conn, "classes": classes}, fh)


if __name__ == "__main__":
    main()
