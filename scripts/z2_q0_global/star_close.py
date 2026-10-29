"""Close the random star model of global_anchor.py by the partial graph.  EXPLORED.

  python3 -I star_close.py screen Q0_CTL.pkl
  python3 -I star_close.py close KSPEC NCASES SEED [STEPS] [MODE] [ANCHORS] [TLIM]

The stars mu_p, nu_p (p in N(a)) fix every adjacency of the residual graph except
the far-far pairs {p,u}, {q,w} on four distinct matching edges:
  a ~ every point;  x ~ x';  x ~ {x, y};  no other point adjacencies;
  {p,u} ~ {p,w}   iff  mu_p(u) = w;
  {p,u} ~ {p',w}  iff  nu_p(u) = w'      (nu = nu-tilde, beta_p(u) = nu_p(u)').
On this partial graph (entries 1, 0 or unknown) every srg(v, k, 1, 2) satisfies,
for each pair x != y, with c1 = common neighbours over known-1 entries and
c* = common neighbours over entries that are 1 or unknown:
  c1 <= 1 if x ~ y,  c1 <= 2 otherwise,  c* >= 1 if x ~ y,  c* >= 2 if x !~ y,
  c* >= 1 if the pair is unknown,  and every degree d1 <= k <= d*.
All k-general.  `screen` checks them, and the known entries against X, on the
controls.  `close` draws stars as global_anchor.draw_stars does, then repairs the
non-twin parts of the even stars by local search until the violation count is 0,
and runs MODE (lp, gf2, farkas, none) of global_anchor on the closed stars.
"""
import os
import pickle
import random
import sys
import time
from collections import Counter

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import global_anchor as ga  # noqa: E402

TW = ga.TW


def partial_graph(m, mu, nu):
    """Known-1 and unknown masks on a + 2m points + far vertices.  mu[p][u], nu[p][u]."""
    n2 = 2 * m
    far = [(x, y) for x in range(n2) for y in range(x + 1, n2) if x // 2 != y // 2]
    idx = {v: i for i, v in enumerate(far)}
    fid = lambda x, y: 1 + n2 + idx[(min(x, y), max(x, y))]
    N = 1 + n2 + len(far)
    K1 = np.zeros((N, N), dtype=np.int32)
    U = np.zeros((N, N), dtype=np.int32)
    for x in range(n2):
        K1[0, 1 + x] = K1[1 + x, 0] = 1
        K1[1 + x, 1 + TW(x)] = 1
    for (x, y) in far:
        i = fid(x, y)
        K1[1 + x, i] = K1[i, 1 + x] = 1
        K1[1 + y, i] = K1[i, 1 + y] = 1
    conflicts = 0
    for i, (x, y) in enumerate(far):
        for j in range(i + 1, len(far)):
            z, w = far[j]
            ex = {x // 2, y // 2}
            if not ({z // 2, w // 2} & ex):
                U[1 + n2 + i, 1 + n2 + j] = U[1 + n2 + j, 1 + n2 + i] = 1
                continue
            reads = []
            for p, u in ((x, y), (y, x)):
                for q, r in ((z, w), (w, z)):
                    if q == p:
                        reads.append(int(mu[p][u] == r))
                    elif q == TW(p):
                        reads.append(int(nu[p][u] == TW(r)))
            if len(set(reads)) != 1:
                conflicts += 1
            if reads[0]:
                K1[1 + n2 + i, 1 + n2 + j] = K1[1 + n2 + j, 1 + n2 + i] = 1
    return K1, U, far, conflicts


def violations(K1, U, k):
    P = K1 + U
    c1 = K1 @ K1
    cs = P @ P
    N = K1.shape[0]
    off = ~np.eye(N, dtype=bool)
    adj = (K1 == 1) & off
    non = (K1 == 0) & (U == 0) & off
    unk = (U == 1)
    v = Counter()
    v["lam_hi"] = int(np.maximum(c1 - 1, 0)[adj].sum())
    v["mu_hi"] = int(np.maximum(c1 - 2, 0)[non].sum())
    v["unk_hi"] = int(np.maximum(c1 - 2, 0)[unk].sum())
    v["lam_lo"] = int(np.maximum(1 - cs, 0)[adj].sum())
    v["mu_lo"] = int(np.maximum(2 - cs, 0)[non].sum())
    v["unk_lo"] = int(np.maximum(1 - cs, 0)[unk].sum())
    d1, ds = K1.sum(1), P.sum(1)
    v["deg_hi"] = int(np.maximum(d1 - k, 0).sum())
    v["deg_lo"] = int(np.maximum(k - ds, 0).sum())
    return v


# ---------------------------------------------------------------- screen

def cmd_screen(path):
    CTL = pickle.load(open(path, "rb"))
    T = Counter()
    for c in CTL:
        m = c["m"]
        K1, U, far, conf = partial_graph(m, c["mu"], c["nu"])
        T[f"m={m} controls"] += 1
        T[f"m={m} read conflicts"] += conf
        X = np.asarray(c["X"])
        NE = [tuple(e) for e in c["NE"]]
        assert sorted(NE) == far
        o = 1 + 2 * m
        perm = [c["idx"][e] for e in far]
        Xf = X[np.ix_(perm, perm)]
        known = U[o:, o:] == 0
        T[f"m={m} known far-far entries"] += int(known.sum())
        T[f"m={m} known entries != X"] += int((K1[o:, o:][known] != Xf[known]).sum())
        for key, val in violations(K1, U, 2 * m).items():
            T[f"m={m} {key}"] += val
    for key in sorted(T):
        print(f"  {key}: {T[key]}")


# ---------------------------------------------------------------- local search

def even_stars(stars):
    return {p: (dict(stars[p][0]), dict(stars[p][1])) for p in range(0, 14, 2)}


def full_stars(ev):
    stars = {}
    for p, (mu, nu) in ev.items():
        stars[p] = (mu, nu)
        stars[p + 1] = ({x: TW(mu[TW(x)]) for x in mu}, {x: TW(nu[TW(x)]) for x in nu})
    return stars


def score(ev):
    st = full_stars(ev)
    K1, U, _, conf = partial_graph(7, {p: st[p][0] for p in st}, {p: st[p][1] for p in st})
    v = violations(K1, U, 14)
    return sum(v.values()) + 100 * conf, v


def move(ev, rng):
    """Re-pair two non-twin pairs of one even star; keeps fixed-point-free, no twin pair."""
    p = rng.randrange(0, 14, 2)
    which = rng.randrange(2)
    f = ev[p][which]
    pairs = sorted({(min(x, f[x]), max(x, f[x])) for x in f if f[x] != TW(x)})
    if len(pairs) < 2:
        return None
    (x, y), (z, w) = rng.sample(pairs, 2)
    if rng.random() < 0.5:
        new = ((x, z), (y, w))
    else:
        new = ((x, w), (y, z))
    if any(s // 2 == t // 2 for s, t in new):
        return None
    g = dict(f)
    for s, t in new:
        g[s], g[t] = t, s
    out = dict(ev)
    out[p] = (g, ev[p][1]) if which == 0 else (ev[p][0], g)
    return out


def close(stars, rng, steps, temp=0.5):
    ev = even_stars(stars)
    cur, v = score(ev)
    best = (cur, ev, v)
    t0 = time.time()
    for it in range(steps):
        if cur == 0:
            break
        nxt = move(ev, rng)
        if nxt is None:
            continue
        s, vv = score(nxt)
        if s <= cur or rng.random() < np.exp((cur - s) / temp):
            ev, cur, v = nxt, s, vv
            if cur < best[0]:
                best = (cur, ev, v)
    return best[0], full_stars(best[1]), best[2], it + 1, time.time() - t0


def lp_status(rows, tlim, verbose=False):
    """Feasibility of {0 <= x <= 1 : A x = b}: 0 feasible, 2 infeasible, other = undecided."""
    from scipy.optimize import linprog
    A, b = ga.to_csr(rows)
    t0 = time.time()
    res = linprog(np.zeros(rows.nvar), A_eq=A, b_eq=b, bounds=(0, 1), method="highs",
                  options={"time_limit": tlim, "presolve": True})
    if verbose:
        print(f"  linprog vars {rows.nvar} rows {len(rows.fam)} status {res.status} "
              f"{time.time()-t0:.1f}s ({res.message[:60]})", flush=True)
    return res.status


def cmd_close(argv):
    kspec, ncases, seed = argv[0], int(argv[1]), int(argv[2])
    steps = int(argv[3]) if len(argv) > 3 else 4000
    mode = argv[4] if len(argv) > 4 else "lp"
    aspec = argv[5] if len(argv) > 5 else "0"
    tlim = float(argv[6]) if len(argv) > 6 else 60.0
    K = ga.parse_k(kspec)
    anchors = list(range(7)) if aspec == "all" else [int(t) for t in aspec.split(",")]
    rng = random.Random(seed)
    tally = Counter()
    for case in range(ncases):
        a, stars = ga.draw_stars(K, rng)
        s0, v0 = score(even_stars(stars))
        s, stars, v, it, dt = close(stars, rng, steps)
        print(f"case {case} K {sorted(K)} violations {s0} -> {s} after {it} steps {dt:.1f}s "
              f"{ {k: x for k, x in v.items() if x} }", flush=True)
        if s:
            tally["not closed"] += 1
            continue
        tally["closed"] += 1
        print(f"  {ga.star_line(a, stars)}", flush=True)
        empties = {e: ga.build_options(stars, e, ga.sat_of(K, e))[4] for e in range(7)}
        if any(empties.values()):
            print(f"  pins leave empty orbits {empties}", flush=True)
            tally["closed, empty orbit"] += 1
            continue
        if mode == "none":
            continue
        if mode == "lp7":
            # each anchor alone, then all anchors with cross links (linprog, HiGHS)
            bad = []
            for e in anchors:
                r1, _, _ = ga.build(K, stars, [e])
                r1.drop(lambda f: f.endswith(".cap"))
                if lp_status(r1, tlim) != 0:
                    bad.append(e)
            print(f"  single-anchor LP infeasible at {bad}", flush=True)
            if bad:
                tally[f"single-anchor infeasible ({len(bad)} anchors)"] += 1
                continue
            rows, data, info = ga.build(K, stars, anchors)
            rows.drop(lambda f: f.endswith(".cap"))
            st = lp_status(rows, tlim, verbose=True)
            tally[f"joint lp status {st}"] += 1
            if st == 0 and os.environ.get("MILP_ANCHOR0"):
                r0, _, _ = ga.build(K, stars, [0])
                r0.drop(lambda f: f.endswith(".cap"))
                res = ga.solve_milp(r0, float(os.environ["MILP_ANCHOR0"]), integral=True)
                tally[f"anchor-0 milp status {res.status}"] += 1
            continue
        rows, data, info = ga.build(K, stars, anchors)
        print(f"  vars {rows.nvar} rows {len(rows.fam)} {info}", flush=True)
        if mode == "gf2":
            verdict, rank, cert = ga.gf2_eliminate(rows)
            print(f"  GF(2) {verdict} rank {rank}", flush=True)
            tally[f"gf2 {verdict}"] += 1
            if cert:
                ga.report_cert(rows, cert)
            continue
        rows.drop(lambda f: f.endswith(".cap"))
        res = ga.solve_milp(rows, tlim, integral=False)
        tally[f"lp status {res.status}"] += 1
        if res.status == 2 and mode == "farkas":
            ga.farkas(rows, tlim)
    print(f"tally {dict(tally)}", flush=True)


def main():
    if sys.argv[1] == "screen":
        cmd_screen(sys.argv[2])
    elif sys.argv[1] == "close":
        cmd_close(sys.argv[2:])
    else:
        raise SystemExit("usage: star_close.py screen PKL | close KSPEC NCASES SEED [STEPS] [MODE] [ANCHORS] [TLIM]")


if __name__ == "__main__":
    main()
