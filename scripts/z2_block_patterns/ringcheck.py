"""Consistency of the block-filtered option systems over Z/q (note 25, leads 1 and 3).  EXPLORED.

The rows of global_anchor.fill_anchor (orbit, A, B, Bov, Btw, C4) and the cross links are
integer identities; the capacity rows are valid mod 2 only and are dropped here.  For a prime
power q = p^e, A x = b (mod q) with x free in Z/q is decided by elimination on unit pivots:
pivot rows can always be met by their pivot variable, the remaining rows have all entries in
pZ/q, so b must be divisible by p there and the quotient system is solved mod p^(e-1).
A GF(2) inconsistency is the case q = 2.  Over Z/q the 0/1 bounds are lost; a q-inconsistency
is still a valid refutation of the drawn star (every 0/1 solution is a Z/q solution).

  python3 -I ringcheck.py force PATTERN NCASES SEED [STEPS]   anchor 0 with forced block sizes
  python3 -I ringcheck.py k KSPEC ANCHORS NCASES SEED [STEPS]  closed stars with kind-2 set KSPEC
  environment: PINS=0, NOCLOSE=1 as in block_search.py; MODS (default 2,3,4,8,9)

Columns are deduplicated first (equal columns do not change the Z/q span).
"""
import os
import random
import sys
from collections import Counter

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "z2_kempty_vertex"))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "z2_q0_global"))
import block_search as bs  # noqa: E402
import global_anchor as ga  # noqa: E402
import star_close as sc  # noqa: E402

MODS = [int(x) for x in os.environ.get("MODS", "2,3,4,8,9").split(",")]


def dense(rows):
    """Integer matrix (rows x distinct columns) and rhs, capacity rows removed."""
    keep = [i for i, f in enumerate(rows.fam) if not f.endswith(".cap")]
    cols = {}
    for r, i in enumerate(keep):
        for c, v in zip(rows.cols[i], rows.vals[i]):
            cols.setdefault(c, {})
            cols[c][r] = cols[c].get(r, 0) + v
    uniq = {tuple(sorted((r, v) for r, v in d.items() if v)) for d in cols.values()}
    uniq.discard(())
    M = np.zeros((len(keep), len(uniq)), dtype=np.int64)
    for j, col in enumerate(uniq):
        for r, v in col:
            M[r, j] = v
    b = np.array([rows.rhs[i] for i in keep], dtype=np.int64)
    return M, b, [rows.fam[i] for i in keep]


def factor(q):
    for p in (2, 3, 5, 7):
        if q % p == 0:
            e = 0
            while q % p == 0:
                q //= p
                e += 1
            assert q == 1, "prime powers only"
            return p, e
    raise ValueError(q)


def consistent_mod(M, b, q):
    """(verdict, list of unit-pivot counts per level)."""
    p, e = factor(q)
    A = (M % q).astype(np.int32)
    rhs = (b % q).astype(np.int32)
    ranks = []
    for level in range(e):
        mod = p ** (e - level)
        A %= mod
        rhs %= mod
        act = np.ones(A.shape[0], dtype=bool)
        npiv = 0
        # one pass suffices: a row with no unit entry at its turn keeps none afterwards
        for r in range(A.shape[0]):
            nzu = np.flatnonzero(A[r] % p)
            if not len(nzu):
                continue
            cj = nzu[0]
            inv = pow(int(A[r, cj]), -1, mod)
            A[r] = (A[r] * inv) % mod
            rhs[r] = (rhs[r] * inv) % mod
            colv = A[:, cj].copy()
            colv[r] = 0
            nz = np.flatnonzero(colv)
            if len(nz):
                A[nz] = (A[nz] - np.outer(colv[nz], A[r])) % mod
                rhs[nz] = (rhs[nz] - colv[nz] * rhs[r]) % mod
            act[r] = False
            npiv += 1
        ranks.append(npiv)
        rest = np.flatnonzero(act)
        if (rhs[rest] % p).any():
            return "INCONSISTENT", ranks
        if level == e - 1:
            return "consistent", ranks
        A = A[rest] // p
        rhs = rhs[rest] // p
    return "consistent", ranks


def run_rows(rows, label, tally):
    M, b, fam = dense(rows)
    out = []
    for q in MODS:
        v, rk = consistent_mod(M, b, q)
        tally[f"{label} mod {q} {v}"] += 1
        out.append(f"mod {q} {v} {rk}")
    return f"rows {M.shape[0]} distinct cols {M.shape[1]}; " + "; ".join(out)


def main_force(argv):
    pattern, ncases, seed = argv[0], int(argv[1]), int(argv[2])
    steps = int(argv[3]) if len(argv) > 3 else 4000
    rng = random.Random(seed)
    tally = Counter()
    for case in range(ncases):
        stars = bs.forced_stars(pattern, rng, steps)
        if stars is None:
            tally["not closed"] += 1
            continue
        for ub in (False, True):
            rows, info = bs.build_rows(stars, [0], ub)
            if rows is None:
                tally[f"blocks={ub} empty orbit"] += 1
                continue
            msg = run_rows(rows, f"blocks={ub}", tally)
            print(f"case {case} blocks={ub} {info} {msg}", flush=True)
    print(f"pattern {pattern} pins {bs.PINS} tally {dict(sorted(tally.items()))}", flush=True)


def main_k(argv):
    K = ga.parse_k(argv[0])
    anchors = list(range(7)) if argv[1] == "all" else [int(x) for x in argv[1].split(",")]
    ncases, seed = int(argv[2]), int(argv[3])
    steps = int(argv[4]) if len(argv) > 4 else 4000
    rng = random.Random(seed)
    tally = Counter()
    for case in range(ncases):
        a, stars = ga.draw_stars(K, rng)
        s, stars, v, it, dt = sc.close(stars, rng, steps)
        if s:
            tally["not closed"] += 1
            continue
        pats = {e: tuple(sorted(len(x) for x in bs.blocks(stars, e))) for e in range(7)}
        rows, info = bs.build_rows(stars, anchors, True)
        if rows is None:
            tally["empty orbit"] += 1
            print(f"case {case} patterns {pats} {info}", flush=True)
            continue
        msg = run_rows(rows, "blocks", tally)
        print(f"case {case} patterns {pats} {info} {msg}", flush=True)
    print(f"K {argv[0]} anchors {anchors} pins {bs.PINS} tally {dict(sorted(tally.items()))}",
          flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "force":
        main_force(sys.argv[2:])
    else:
        main_k(sys.argv[2:])
