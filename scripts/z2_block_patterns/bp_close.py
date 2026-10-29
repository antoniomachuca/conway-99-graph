"""Own-edge (pin) form of the block law; star closure with it (note 25, section 4).  EXPLORED.

For an anchor edge e (points p = 2e, p' = 2e+1), a far vertex v = {x, y} avoiding E_e and the
block B_x of the edge of x at anchor e, the pins (note 22 section 2.1) and ODD give

  c_x(v) := |(Phi_p(v) u Psi_p(v)) & E_x|
          = [mu_x(p) = y] + [mu_x(p') = y] + [nu_x(y) = p'] + [nu_x(y) = p]     (k-general)

(the four bits x in Phi, x' in Phi, x in Psi, x' in Psi).  The block law (k = 14) bounds them:

  BPin   B_x = B_y = B:   c_x(v) + c_y(v) <= |B| - 2
  BPout  B_x != B_y:      c_x(v) <= |B_x| - 1   and   c_y(v) <= |B_y| - 1

For a 2-block {s, s'} at e, BPin with x in E_s, y in E_s' says mu_x and nu_x do not link E_e
with E_s' (BP of note 25).  For singleton blocks both bounds follow from kind 2 (k-general).

  python3 -I bp_close.py screen CACHE                 own-bit bounds on the controls
  python3 -I bp_close.py force PATTERN NCASES SEED [STEPS] [MODE]
        K = empty stars with the given anchor-0 block sizes, closed by star_close moves with
        score = partial-graph violations + BP excess (anchor-0 star kept); MODE none | gf2 | lp | lp0 (anchor 0 only) | ring | farkas (anchors 0 and 0..6 for gf2, 0 and 0,1,2 otherwise)
        env EQ=1 (default): nu_0 = mu_0 on 2-blocks (lemma 2B of note 25); with NOCLOSE=1 (and
        usually PINS=0) the stars are not closed and only anchor 0 is solved
  python3 -I bp_close.py diag PATTERN NCASES SEED [STEPS]   best closure score (env BP=0, SHOW=1)
"""
import os
import pickle
import random
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "z2_kempty_vertex"))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "z2_q0_global"))
import block_search as bs  # noqa: E402
import global_anchor as ga  # noqa: E402
import line_law as ll  # noqa: E402
import star_close as sc  # noqa: E402

TW = ga.TW


def own_bits(mu, nu, e, x, y):
    p, q = 2 * e, 2 * e + 1
    return int(mu[x][p] == y) + int(mu[x][q] == y) + int(nu[x][y] in (p, q))


def bp_excess(mu, nu, m, blocks_of):
    """Total excess over the bounds BPin / BPout, all anchors; blocks_of(e) -> list of blocks."""
    tot = Counter()
    for e in range(m):
        bl = blocks_of(e)
        where = {j: B for B in bl for j in B}
        for x in range(2 * m):
            if x // 2 == e:
                continue
            for y in range(x + 1, 2 * m):
                if y // 2 in (e, x // 2):
                    continue
                cx, cy = own_bits(mu, nu, e, x, y), own_bits(mu, nu, e, y, x)
                Bx, By = where[x // 2], where[y // 2]
                if Bx == By:
                    tot["BPin"] += max(0, cx + cy - (len(Bx) - 2))
                else:
                    tot["BPout"] += max(0, cx - (len(Bx) - 1)) + max(0, cy - (len(By) - 1))
    return tot


def cmd_screen(path):
    D = pickle.load(open(path, "rb"))
    T = Counter()
    hist = Counter()
    for c in D:
        m = c["m"]
        blk = lambda e: ll.blocks_at(c["mu"], c["nu"], m, e)
        ex = bp_excess(c["mu"], c["nu"], m, blk)
        T[f"m={m} controls"] += 1
        for kk, v in ex.items():
            T[f"m={m} {kk} excess"] += v
        for e in range(m):
            for B in blk(e):
                hist[(m, len(B))] += 1
    for kk in sorted(T):
        print(f"{kk}: {T[kk]}")
    print("block sizes (m, |B|): count", dict(sorted(hist.items())))


def forced_stars_eq(pattern, rng, steps):
    """block_search.forced_stars, but nu_0 = mu_0 on every 2-block (lemma 2B: forced when the
    block has no twin pair), and closure with the BP score.  None if closure fails."""
    sizes = [int(x) for x in pattern.split(",")]
    want, j = [], 1
    for n in sizes:
        want.append(tuple(range(j, j + n)))
        j += n
    while True:
        a, stars = ga.draw_stars(set(), rng)
        if any(a[0][j] or a[j][0] for j in range(1, 7)):
            continue
        mu, nu = {}, {}
        ok = True
        for B in want:
            pts = [z for b in B for z in (2 * b, 2 * b + 1)]
            m1 = ga.matching_no_twin(pts, rng)
            n1 = dict(m1) if (m1 is not None and len(B) == 2) else ga.matching_no_twin(pts, rng)
            if m1 is None or n1 is None:
                ok = False
                break
            mu.update(m1)
            nu.update(n1)
        if not ok or bs.blocks({0: (mu, nu)}, 0) != sorted(want):
            continue
        ev = sc.even_stars(stars)
        ev[0] = (mu, nu)
        stars = sc.full_stars(ev)
        break
    if os.environ.get("NOCLOSE"):
        return stars
    orig = sc.move

    def move0(ev_, rng_):
        out = orig(ev_, rng_)
        if out is not None and out[0] != ev_[0]:
            return None
        return out

    sc.move = move0
    try:
        s, stars, v, it, dt = sc.close(stars, rng, steps)
    finally:
        sc.move = orig
    if s or bs.blocks(stars, 0) != sorted(want):
        return None
    return stars


def star_maps(stars):
    return {p: stars[p][0] for p in stars}, {p: stars[p][1] for p in stars}


def bp_score_of(ev):
    st = sc.full_stars(ev)
    mu, nu = star_maps(st)
    ex = bp_excess(mu, nu, 7, lambda e: bs.blocks(st, e))
    return sum(ex.values()), ex


def make_score(orig):
    def score(ev):
        s, v = orig(ev)
        b, ex = bp_score_of(ev)
        v = Counter(v)
        v.update(ex)
        return s + b, v
    return score


def cmd_force(argv):
    pattern, ncases, seed = argv[0], int(argv[1]), int(argv[2])
    steps = int(argv[3]) if len(argv) > 3 else 4000
    mode = argv[4] if len(argv) > 4 else "none"
    rng = random.Random(seed)
    tally = Counter()
    if os.environ.get("EQ", "1") == "0":
        os.environ.pop("NOCLOSE", None)
    orig = sc.score
    sc.score = make_score(orig)
    try:
        for case in range(ncases):
            if os.environ.get("EQ", "1") != "0":
                stars = forced_stars_eq(pattern, rng, steps)
            else:
                stars = bs.forced_stars(pattern, rng, steps)
            if stars is None:
                tally["not closed"] += 1
                print(f"case {case} not closed", flush=True)
                continue
            tally["closed"] += 1
            b, ex = bp_score_of(sc.even_stars(stars))
            assert b == 0 or os.environ.get("NOCLOSE"), ex
            pats = {e: tuple(sorted(len(x) for x in bs.blocks(stars, e))) for e in range(7)}
            print(f"case {case} closed; patterns {pats}", flush=True)
            if mode == "none":
                continue
            sets = ([0], list(range(7))) if mode == "gf2" else ([0], [0, 1, 2])
            if mode == "lp0":
                sets, mode_ = ([0],), "lp"
            else:
                mode_ = mode
            for anchors in ([0],) if os.environ.get("NOCLOSE") else sets:
                rows, info = bs.build_rows(stars, anchors, True)
                tag = "a" + "".join(map(str, anchors))
                if rows is None:
                    tally[f"{tag} empty orbit"] += 1
                    print(f"  {tag}: {info}", flush=True)
                    continue
                if mode_ == "gf2":
                    verdict, rank, cert = ga.gf2_eliminate(rows)
                    tally[f"{tag} GF(2) {verdict}"] += 1
                    msg = ""
                    if cert:
                        fam = Counter(rows.fam[i].split(".")[-1] for i in cert)
                        msg = f" certificate {len(cert)} rows {dict(fam)} rhs {sum(rows.rhs[i] for i in cert)}"
                    print(f"  {tag} {info} GF(2) {verdict} rank {rank}{msg}", flush=True)
                elif mode_ == "ring":
                    import ringcheck as rc
                    msg = rc.run_rows(rows, tag, tally)
                    print(f"  {tag} {info} {msg}", flush=True)
                elif mode_ == "farkas":
                    if anchors != [0]:
                        continue
                    rows.drop(lambda f: f.endswith(".cap"))
                    y = ga.farkas(rows, 120.0)
                    tally[f"{tag} farkas {'found' if y is not None else 'none'}"] += 1
                elif mode_ == "lp":
                    rows.drop(lambda f: f.endswith(".cap"))
                    st = sc.lp_status(rows, 60.0)
                    tally[f"{tag} LP status {st}"] += 1
                    print(f"  {tag} {info} LP status {st}", flush=True)
    finally:
        sc.score = orig
    print(f"pattern {pattern} tally {dict(sorted(tally.items()))}", flush=True)


def show_mu_hi(st):
    """Print the non-adjacent pairs with more than 2 known common neighbours."""
    import numpy as np
    mu, nu = star_maps(st)
    K1, U, far, conf = sc.partial_graph(7, mu, nu)
    name = ["a"] + [f"{x}" for x in range(14)] + [f"{{{x},{y}}}" for x, y in far]
    c1 = K1 @ K1
    N = K1.shape[0]
    for i in range(N):
        for j in range(i + 1, N):
            if K1[i, j] == 0 and U[i, j] == 0 and c1[i, j] > 2:
                com = [name[z] for z in np.flatnonzero(K1[i] & K1[j])]
                print(f"    mu_hi {name[i]} {name[j]} common {com}", flush=True)
    print(f"    mu_0 {sorted(mu[0].items())} nu_0 {sorted(nu[0].items())}", flush=True)


def cmd_diag(argv):
    """Best closure score and violation breakdown for forced anchor-0 patterns (BP=0: no BP)."""
    pattern, ncases, seed = argv[0], int(argv[1]), int(argv[2])
    steps = int(argv[3]) if len(argv) > 3 else 4000
    use_bp = os.environ.get("BP", "1") != "0"
    rng = random.Random(seed)
    os.environ["NOCLOSE"] = "1"
    orig_score, orig_move = sc.score, sc.move
    if use_bp:
        sc.score = make_score(orig_score)

    def move0(ev_, rng_):
        out = orig_move(ev_, rng_)
        if out is not None and out[0] != ev_[0]:
            return None
        return out

    sc.move = move0
    try:
        for case in range(ncases):
            stars = bs.forced_stars(pattern, rng, steps)
            s0, v0 = sc.score(sc.even_stars(stars))
            s, st, v, it, dt = sc.close(stars, rng, steps)
            pats = {e: tuple(sorted(len(x) for x in bs.blocks(st, e))) for e in range(7)}
            print(f"case {case} start {s0} best {s} after {it} steps {dt:.0f}s "
                  f"{ {k: x for k, x in v.items() if x} } patterns {pats}", flush=True)
            if os.environ.get("SHOW") and s:
                show_mu_hi(st)
    finally:
        sc.score, sc.move = orig_score, orig_move


if __name__ == "__main__":
    if sys.argv[1] == "screen":
        cmd_screen(sys.argv[2])
    elif sys.argv[1] == "diag":
        cmd_diag(sys.argv[2:])
    else:
        cmd_force(sys.argv[2:])
