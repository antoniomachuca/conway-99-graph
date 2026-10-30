"""Positive controls for the integer step (prompt 31b section 1.4).  EXPLORED tool.

  python3 -I intstep_controls.py Q0_CTL.pkl GRAPH INV E MODE [EXTRA [TLIM]]

Builds the one-point system of optsys.py at the anchor E of a control involution, from the
control's own star at u = 2E, with the control's K-edges at E as kind-2 edges (G1, and the
k-general count G3 with (k - 4)(k - 14)/4 cell-free orbits per kind-2 edge).  Pins come from the
control's stars at the other points (a superset of the local system, which has no pins).
Then:
  * plug-in: the control's own option (Phi_u(v), Phi_u(tv)) of every orbit is in the option list
    and the control's point satisfies every row;
  * MODE = solve: GF(2), LP and the 0-1 MILP on the option set restricted to the true option
    plus EXTRA random others per orbit (all options if EXTRA = all);
  * the A_W stage on the control's own options: the control's A_W must satisfy every row, and
    the solver is run on the exact cover with lambda/mu row generation.
"""
import os
import pickle
import random
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import optsys as osy  # noqa: E402
import aw  # noqa: E402
import intstep  # noqa: E402


def main():
    path, graph, inv, e, mode = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    extra = sys.argv[6] if len(sys.argv) > 6 else "50"
    tlim = float(sys.argv[7]) if len(sys.argv) > 7 else 600.0
    C = [c for c in pickle.load(open(path, "rb")) if c["graph"] == graph]
    c = C[inv]
    m = c["m"]
    k = 2 * m
    u = 2 * e
    stars = {p: (c["mu"][p], c["nu"][p]) for p in range(2 * m)}
    K = {tuple(sorted(p)) for p in c["K"]}
    sat = tuple(sorted(j for j in range(m) if j != e and tuple(sorted((e, j))) in K))
    idx, phi = c["idx"], c["phi"]
    true = {}
    for oi, (x, y) in enumerate(osy.far_orbits(m, {e})):
        v = (x, y)
        tv = tuple(sorted((x ^ 1, y ^ 1)))
        A = sum(1 << z for z in phi[u][idx[v]])
        B = sum(1 << z for z in phi[u][idx[tv]])
        true[oi] = (A, B)
    rng = random.Random(1)
    keep = None
    an_full = osy.Anchor(m, e, stars[u][0], stars[u][1], sat, False, stars=stars)
    per = {}
    for o in an_full.opts:
        per.setdefault(o[0], []).append((o[3], o[4]))
    missing = sum(1 for oi, ab in true.items() if ab not in per.get(oi, []))
    print(f"{graph} inv {inv} m={m} anchor {e}: K-edges at anchor {sat}, block type "
          f"{intstep.block_type(stars[u][0], stars[u][1], [j for j in range(m) if j != e and j not in sat])}; "
          f"orbits {len(an_full.orbs)}, options with pins {len(an_full.opts)}, "
          f"true option missing from the option list in {missing} orbits", flush=True)
    rows, bases, _ = osy.build(m, k, [an_full], links=False)
    pos = {(o[0], o[3], o[4]): j for j, o in enumerate(an_full.opts)}
    x = np.zeros(rows.nvar, dtype=np.int64)
    for oi, (A, B) in true.items():
        if (oi, A, B) in pos:
            x[pos[(oi, A, B)]] = 1
    bad = osy.check_point(rows, x)
    fam = {}
    for r in bad:
        fam[rows.fam[r]] = fam.get(rows.fam[r], 0) + 1
    print(f"  plug-in: rows {len(rows.fam)}, violated by the control's point {len(bad)} {fam}", flush=True)
    if mode == "solve":
        if extra != "all":
            ne = int(extra)
            chosen = {}
            for oi, lst in per.items():
                others = [ab for ab in lst if ab != true[oi]]
                chosen[oi] = set([true[oi]] + rng.sample(others, min(ne, len(others))))
            keep = lambda oi, A, B: (A, B) in chosen[oi]
            an = osy.Anchor(m, e, stars[u][0], stars[u][1], sat, False, stars=stars, keep=keep)
        else:
            an = an_full
        rows, bases, _ = osy.build(m, k, [an], links=False)
        if rows.nvar == 0:
            nz = sum(1 for r in rows.rhs if r)
            print(f"  no variables (W is empty); rows {len(rows.fam)}, rows with nonzero rhs {nz}",
                  flush=True)
            return
        v, rank, cert = osy.gf2_eliminate(rows)
        print(f"  restricted system: options {len(an.opts)}, rows {len(rows.fam)}; GF(2) {v} rank {rank}",
              flush=True)
        st, dt, _ = intstep.lp_stage(rows, tlim)
        print(f"  LP status {st} ({dt:.1f}s)", flush=True)
        res, dt = intstep.milp_stage(rows, tlim)
        ok = None
        if res.x is not None:
            xs = np.round(res.x).astype(int)
            ok = len(osy.check_point(rows, xs))
        print(f"  MILP status {res.status} ({res.message}) {dt:.1f}s; violated rows of its point {ok}",
              flush=True)
    orbs = osy.far_orbits(m, {e})
    sol = []
    psi_bad = 0
    for oi, (x0, y0) in enumerate(orbs):
        v = (1 << x0) | (1 << y0)
        sol.append((oi, v, osy.tw_mask(v, m), true[oi][0], true[oi][1]))
        psi_bad += int(osy.tw_mask(true[oi][1], m) != sum(1 << z for z in c["psi"][u][idx[(x0, y0)]]))
    print(f"  t(Phi_u(tv)) != Psi_u(v) in {psi_bad} orbits", flush=True)
    verts = []
    for (x0, y0) in orbs:
        verts.append((x0, y0))
        verts.append(tuple(sorted((x0 ^ 1, y0 ^ 1))))
    X = np.asarray(c["X"])
    AWt = X[np.ix_([idx[w] for w in verts], [idx[w] for w in verts])].astype(np.int64)
    t0 = time.time()
    res = aw.aw_stage(m, k, an_full, sol, tlim, 40, AW_true=AWt)
    res.pop("AW", None)
    print(f"  A_W stage on the control's options ({time.time()-t0:.1f}s): {res}", flush=True)


if __name__ == "__main__":
    main()
