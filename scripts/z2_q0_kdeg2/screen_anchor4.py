"""Screen the anchor-4 identities and S1 on the 363 control involutions.  EXPLORED.

  python3 -I screen_anchor4.py Q0_CTL.pkl

The cache is the one built from scripts/z2_nontwin_controls.py (Paley9, BvLS,
Gamma', Gamma3, Gamma4).  Nothing is written.

  S1      mass 1 on a kind-2 edge-pair, for an orbit that avoids both edges.
          k = 14.  Must fail for m = 11 and hold for m = 2.
  CROSS04 4 in Phi_0(v) iff 0 in Phi_4(v), and at flip v.  k-general.
  CROSS24 4 in Phi_2(v) iff 2 in Phi_4(v), and at flip v.  k-general.
  FLIP5   5 in Phi_0(v) iff 1 in Phi_4(flip v),
          5 in Phi_2(v) iff 3 in Phi_4(flip v),
          and the two statements with v and flip v exchanged.  k-general.
  NOTWIN  a far vertex is not adjacent to its flip.  The degree row uses this.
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
    edges = [(p // 2, q // 2) for p, q in NE]
    idx = {tuple(sorted(pq)): i for i, pq in enumerate(NE)}
    TALLY[f"controls m={m}"] += 1

    K = set(tuple(sorted(p)) for p in c["K"])
    s1_n = s1_bad = 0
    for (i, j) in K:
        for vi, (e1, e2) in enumerate(edges):
            if min(NE[vi]) % 2 != 0:
                continue
            if i in (e1, e2) or j in (e1, e2):
                continue
            want = {i, j}
            mass = sum(1 for t in np.flatnonzero(X[vi]) if set(edges[t]) == want)
            s1_n += 1
            if mass != 1:
                s1_bad += 1
    TALLY["S1 instances"] += s1_n
    TALLY["S1 failures"] += s1_bad
    TALLY[f"S1 instances m={m}"] += s1_n
    TALLY[f"S1 failures m={m}"] += s1_bad

    def has(p, vi):
        return vi in phi[p]

    def bit(p, vi, z):
        return z in phi[p][vi]

    # Anchor-4 cross links and the flip reading of point 5.
    # Only when the points exist (m > 2) and v avoids the two edges.
    # (name, point p, point q, edge of p, edge of q, (z at p, z at q, read q at flip))
    specs = (
        ("CROSS04", 0, 4, 0, 2, (4, 0, False)),
        ("CROSS24", 2, 4, 1, 2, (4, 2, False)),
        ("FLIP5-04", 0, 4, 0, 2, (5, 1, True)),
        ("FLIP5-24", 2, 4, 1, 2, (5, 3, True)),
    )
    if m >= 3:
        for name, p, q, ep, eq, (zp, zq, flipped) in specs:
            n = bad = miss = 0
            for vi, (e1, e2) in enumerate(edges):
                if min(NE[vi]) % 2 != 0:
                    continue
                if ep in (e1, e2) or eq in (e1, e2):
                    continue
                fvi = flip[vi]
                for left_v, right_v in ((vi, fvi if flipped else vi),
                                        (fvi, vi if flipped else fvi)):
                    n += 1
                    if not has(p, left_v) or not has(q, right_v):
                        miss += 1
                        bad += 1
                        continue
                    if bit(p, left_v, zp) != bit(q, right_v, zq):
                        bad += 1
            TALLY[f"{name} instances"] += n
            TALLY[f"{name} failures"] += bad
            TALLY[f"{name} missing"] += miss

    nt_n = nt_bad = 0
    for vi in range(len(NE)):
        if min(NE[vi]) % 2 != 0:
            continue
        nt_n += 1
        if X[vi, flip[vi]] != 0:
            nt_bad += 1
    TALLY["NOTWIN instances"] += nt_n
    TALLY["NOTWIN failures"] += nt_bad


def main():
    for c in CTL:
        screen(c)
    print(f"controls {len(CTL)}")
    for key in sorted(TALLY):
        print(f"{key}: {TALLY[key]}")


if __name__ == "__main__":
    main()
