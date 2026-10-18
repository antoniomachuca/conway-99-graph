"""Track F: generic steps of scratch/twin_obstruction_candidate.md (lead) on both controls.

EXPLORED (numerical). Both Paley(9) (m = 2 matching edges) and BvLS(243) (m = 11) are
all-twin, so every step that does not use m = 7 must hold on them.  Step numbers follow the
candidate note.  H := Q - 2P where P is the mate (other orbit over the same edge pair).
Run: python3 -I scratch/hz2_verify/twin_obstruction_controls.py
"""
import itertools
import random
import sys
from math import comb
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from independent_quotient_check import bvls_field, paley9_field  # noqa: E402


def quotient(A, t, rng):
    n = len(A)
    r = [v for v in range(n) if t[v] == v][0]
    N = [v for v in range(n) if A[r, v]]
    D = [v for v in range(n) if v != r and not A[r, v]]
    E, seen = [], set()
    for p in N:
        if p not in seen:
            E.append((p, t[p])); seen |= {p, t[p]}
    edge = {p: i for i, e in enumerate(E) for p in e}
    orbit_of, reps = {}, []
    for y in D:
        if y not in orbit_of:
            pair = [y, t[y]]; rng.shuffle(pair)
            orbit_of[y] = orbit_of[t[y]] = len(reps); reps.append(pair[0])
    m = len(reps)
    Q = np.array([[A[y, z] + A[y, t[z]] for z in reps] for y in reps])
    e = [frozenset(edge[p] for p in N if A[y, p]) for y in reps]
    return Q, e, len(E)


def run(name, A, t, rng):
    Q, e, ne = quotient(A, t, rng)
    m = len(Q)
    mate = {}
    for o in range(m):
        others = [o2 for o2 in range(m) if o2 != o and e[o2] == e[o]]
        assert len(others) == 1
        mate[o] = others[0]
    P = np.zeros((m, m), dtype=int)
    for o in range(m):
        P[o, mate[o]] = 1
    H = Q - 2 * P
    res = {}
    res["all-twin: Q(x, Px) = 2 for all x"] = all(Q[o, mate[o]] == 2 for o in range(m))
    res["step 1: Q(x,z) = 0 if e(z) meets e(x), z != Px"] = all(
        Q[x, z] == 0 for x in range(m) for z in range(m) if z != mate[x] and e[x] & e[z])
    res["step 1: remaining row sum = 2(m-2)"] = all(
        H[x].sum() == 2 * (ne - 2) for x in range(m))
    res["step 2: no other entry 2"] = ((H == 0) | (H == 1)).all()
    res["step 2: (Q^2)(z, Pz) = 0"] = all((Q @ Q)[z, mate[z]] == 0 for z in range(m))
    blocks = {}
    for x in range(m):
        for z in range(m):
            if not (e[x] & e[z]):
                blocks.setdefault((e[x], e[z]), []).append(H[x, z])
    res["step 2: each disjoint block row has at most one 1"] = all(
        H[x, z] + H[x, mate[z]] <= 1 for x in range(m) for z in range(m) if not (e[x] & e[z]))
    kinds = {}
    for key, vals in blocks.items():
        kinds[sum(vals)] = kinds.get(sum(vals), 0) + 1
    # generic form of step 3 (no commutation assumed): H^2 + 2 H(x,Py) + 2 H(Px,y) + H = 4
    H2 = H @ H
    res["step 3 generic: disjoint a,b"] = all(
        H2[x, y] + 2 * H[x, mate[y]] + 2 * H[mate[x], y] + H[x, y] == 4
        for x in range(m) for y in range(m) if not (e[x] & e[y]))
    res["step 4 generic: intersecting distinct a,b gives (H^2)(x,y) = 3"] = all(
        H2[x, y] == 3 for x in range(m) for y in range(m)
        if len(e[x] & e[y]) == 1)
    # saturation: the step that needs m = 7
    sat = 2 * (ne - 2) == comb(ne - 2, 2)
    full = all(s == 2 for s in kinds)
    print(f"== {name}: matching edges m={ne}, orbits={m}")
    for k, v in res.items():
        print(f"  {'OK  ' if v else 'FAIL'} {k}")
    print(f"  saturation 2(m-2) = C(m-2,2): {2 * (ne - 2)} vs {comb(ne - 2, 2)} -> {sat}")
    print(f"  disjoint 2x2 blocks by number of ones: {dict(sorted(kinds.items()))}"
          f" (all permutation blocks: {full})")
    if ne >= 4:
        # does BvLS satisfy the triangle-balance conclusion of step 3 where blocks are full?
        sig = {}
        for x in range(m):
            for z in range(m):
                if not (e[x] & e[z]) and H[x, z] == 1:
                    sig[(x, z)] = 1
        print(f"  ones of H: {int(H.sum())}")
    return all(res.values())


if __name__ == "__main__":
    rng = random.Random(20261018)
    ok = run("Paley(9)", *paley9_field(), rng)
    ok &= run("BvLS(243)", *bvls_field(), rng)
    print("all generic steps hold on both controls" if ok else "SOME GENERIC STEP FAILED")
    raise SystemExit(0 if ok else 1)
