"""Line law at the lines through a, as an option filter (note 23, lead 1).  EXPLORED.

  python3 -I block_search.py KSPEC NCASES SEED [STEPS] [MODE] [TLIM]
  python3 -I block_search.py force PATTERN NCASES SEED [STEPS]     (PATTERN e.g. 3,3 or 2,2,2)
  environment: PINS=0 drops the pins, CERT=1 prints certificate rows, NOCLOSE=1 skips the
  closure in force mode (only meaningful with PINS=0: the anchor-0 rows use mu_0, nu_0 only)

At the line {a, 2e, 2e+1} the components of A_N are the blocks B of the graph on the edges
j != e with j ~ l iff mu_{2e} or nu_{2e} maps a point of E_j into E_l (line_law.py, BL1).
At k = 14 every far vertex w avoiding edge e satisfies (LL3)

    |w & E_B| + |Phi_{2e}(w) & E_B| + |Psi_{2e}(w) & E_B| = |B|      for every block B.

For a singleton block {s} (kind-2 edge-pair {e, s}) this is S1.  The script draws stars as
global_anchor.draw_stars does, closes them by star_close.close, records the block patterns at
the seven anchors, and for every anchor with a disconnected block graph compares the one-point
system with the plain S1 filter (global_anchor.build_options) and with the block filter.

MODE  none  patterns only
      gf2   GF(2) elimination of the one-point rows at each disconnected anchor, then of all
            seven anchors with cross links, with the block filter
      lp    real relaxation (HiGHS) at each disconnected anchor, with and without the filter
"""
import os
import random
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "z2_q0_global"))
import global_anchor as ga  # noqa: E402
import star_close as sc  # noqa: E402

TW = ga.TW


def blocks(stars, e):
    mu, nu = stars[2 * e]
    par = {j: j for j in range(7) if j != e}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    for f in (mu, nu):
        for u, w in f.items():
            a, b = find(u // 2), find(w // 2)
            if a != b:
                par[a] = b
    out = {}
    for j in par:
        out.setdefault(find(j), []).append(j)
    return sorted(tuple(sorted(b)) for b in out.values())


def emask(B):
    return sum(3 << (2 * j) for j in B)


def build_options_blocks(stars, e, blks, use_pins=True):
    """global_anchor.build_options with the block law in place of S1."""
    opts, orbs, good, points, _ = ga.build_options(stars, e, (), use_pins)
    masks = [(emask(B), len(B)) for B in blks]
    keep = []
    for o in opts:
        oi, v, tv, A, Bo = o
        if all(bin(v & mk).count("1") + bin(A & mk).count("1") + bin(Bo & mk).count("1") == n
               for mk, n in masks):
            keep.append(o)
    hit = {o[0] for o in keep}
    empty = sum(1 for i in range(len(orbs)) if i not in hit)
    return keep, orbs, good, points, empty


PINS = os.environ.get("PINS", "1") != "0"


def build_rows(stars, anchors, use_blocks):
    rows = ga.Rows()
    data = {}
    info = []
    for e in anchors:
        if use_blocks:
            opts, orbs, good, points, empty = build_options_blocks(stars, e, blocks(stars, e), PINS)
        else:
            opts, orbs, good, points, empty = ga.build_options(stars, e, (), PINS)
        if empty:
            return None, f"anchor {e}: {empty} orbits without an option"
        b = rows.add_vars(len(opts))
        ga.fill_anchor(rows, opts, orbs, stars, e, points, good, b, f"a{e}")
        data[e] = (opts, b)
        info.append(f"a{e}:{len(opts)}")
    import itertools
    nl = 0
    for e1, e2 in itertools.combinations(anchors, 2):
        nl += ga.add_links(rows, e1, data[e1][0], data[e1][1], e2, data[e2][0], data[e2][1])
    return rows, " ".join(info) + f" links {nl}"


def forced_stars(pattern, rng, steps):
    """K = empty stars whose anchor-0 blocks have the given sizes, no twin pair at anchor 0.

    The skeleton row and column of edge 0 are zero, so CROSS holds; mu_0 and nu_0 are drawn
    inside the blocks {1..}, then the other even stars are closed by star_close moves that
    leave the anchor-0 star alone.  Returns None if closure fails.
    """
    sizes = [int(x) for x in pattern.split(",")]
    assert sum(sizes) == 6 and min(sizes) >= 2
    want, j = [], 1
    for n in sizes:
        want.append(tuple(range(j, j + n)))
        j += n
    while True:
        a, stars = ga.draw_stars(set(), rng)
        if any(a[0][j] or a[j][0] for j in range(1, 7)):
            continue
        mu, nu = {}, {}
        for B in want:
            pts = [z for b in B for z in (2 * b, 2 * b + 1)]
            m1, n1 = ga.matching_no_twin(pts, rng), ga.matching_no_twin(pts, rng)
            if m1 is None or n1 is None:
                break
            mu.update(m1)
            nu.update(n1)
        else:
            st0 = {0: (mu, nu)}
            if blocks(st0, 0) != sorted(want):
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
        if out is not None and out[0] is not ev_[0] and out[0] != ev_[0]:
            return None
        return out

    sc.move = move0
    try:
        s, stars, v, it, dt = sc.close(stars, rng, steps)
    finally:
        sc.move = orig
    if s or blocks(stars, 0) != sorted(want):
        return None
    return stars


def main_forced():
    pattern, ncases, seed = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    steps = int(sys.argv[5]) if len(sys.argv) > 5 else 4000
    rng = random.Random(seed)
    tally = Counter()
    for case in range(ncases):
        stars = forced_stars(pattern, rng, steps)
        if stars is None:
            tally["not closed"] += 1
            continue
        for ub in (False, True):
            rows, info = build_rows(stars, [0], ub)
            if rows is None:
                tally[f"blocks={ub} empty orbit"] += 1
                print(f"case {case} blocks={ub} {info}", flush=True)
                continue
            verdict, rank, cert = ga.gf2_eliminate(rows)
            tally[f"blocks={ub} {verdict}"] += 1
            msg = ""
            if cert:
                fam = Counter(rows.fam[i].split(".")[1] for i in cert)
                msg = f" certificate {len(cert)} rows {dict(fam)} rhs {sum(rows.rhs[i] for i in cert)}"
                if os.environ.get("CERT"):
                    ga.report_cert(rows, cert)
            print(f"case {case} blocks={ub} {info} GF(2) {verdict} rank {rank}{msg}", flush=True)
    print(f"pattern {pattern} pins {PINS} tally {dict(sorted(tally.items()))}", flush=True)


def main():
    if sys.argv[1] == "force":
        return main_forced()
    kspec, ncases, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    steps = int(sys.argv[4]) if len(sys.argv) > 4 else 4000
    mode = sys.argv[5] if len(sys.argv) > 5 else "none"
    tlim = float(sys.argv[6]) if len(sys.argv) > 6 else 30.0
    K = ga.parse_k(kspec)
    rng = random.Random(seed)
    tally = Counter()
    pat = Counter()
    for case in range(ncases):
        a, stars = ga.draw_stars(K, rng)
        s, stars, v, it, dt = sc.close(stars, rng, steps)
        if s:
            tally["not closed"] += 1
            continue
        tally["closed"] += 1
        bl = {e: blocks(stars, e) for e in range(7)}
        pats = {e: tuple(sorted(len(b) for b in bl[e])) for e in range(7)}
        for e in range(7):
            pat[pats[e]] += 1
        disc = [e for e in range(7) if len(bl[e]) > 1]
        tally[f"disconnected anchors {len(disc)}"] += 1
        print(f"case {case} closed in {it} steps; patterns { {e: pats[e] for e in range(7)} }",
              flush=True)
        if mode == "none" or not disc:
            continue
        for e in disc:
            if mode == "gf2":
                for ub in (False, True):
                    rows, info = build_rows(stars, [e], ub)
                    if rows is None:
                        print(f"  anchor {e} blocks={ub}: {info}", flush=True)
                        tally[f"gf2 blocks={ub} {pats[e]} empty orbit"] += 1
                        continue
                    verdict, rank, cert = ga.gf2_eliminate(rows)
                    print(f"  anchor {e} blocks={ub} {info} GF(2) {verdict} rank {rank}", flush=True)
                    tally[f"gf2 blocks={ub} {pats[e]} {verdict}"] += 1
                    if cert and os.environ.get("CERT"):
                        ga.report_cert(rows, cert)
                    elif cert:
                        fam = Counter(rows.fam[i].split(".")[1] for i in cert)
                        print(f"    certificate {len(cert)} rows {dict(fam)} rhs {sum(rows.rhs[i] for i in cert)}", flush=True)
            elif mode == "lp":
                for ub in (False, True):
                    rows, info = build_rows(stars, [e], ub)
                    if rows is None:
                        tally[f"lp blocks={ub} {pats[e]} empty orbit"] += 1
                        continue
                    rows.drop(lambda f: f.endswith(".cap"))
                    st = sc.lp_status(rows, tlim)
                    print(f"  anchor {e} blocks={ub} {info} LP status {st}", flush=True)
                    tally[f"lp blocks={ub} {pats[e]} status {st}"] += 1
        if mode == "gf2":
            rows, info = build_rows(stars, list(range(7)), True)
            if rows is None:
                print(f"  all anchors, blocks: {info}", flush=True)
                tally["gf2 7 anchors empty orbit"] += 1
            else:
                verdict, rank, cert = ga.gf2_eliminate(rows)
                print(f"  all anchors, blocks {info} GF(2) {verdict} rank {rank}", flush=True)
                tally[f"gf2 7 anchors {verdict}"] += 1
    print(f"patterns over (draw, anchor): {dict(sorted(pat.items()))}")
    print(f"tally {dict(sorted(tally.items()))}", flush=True)


if __name__ == "__main__":
    main()
