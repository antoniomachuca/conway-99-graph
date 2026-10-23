#!/usr/bin/env python3
"""Residual symmetry of the level-3 hZ2 cube leaves (Track A, step 1).

Measurement only.  No solver is run and no Lean process is started.

Question.  A level-3 leaf of `Cube.treeLevel3` (Conway/Z2CubesLevel3.lean) fixes four
partner pairs of flip84-orbits

    L4 = [(cy0, cn_t), (y1_t, s), (y2, r2), (y3, r3)]

and nothing else.  Which matching-preserving relabellings still move it?  The
relabellings allowed by `Z2Block.relabel` are the induced pair maps `rhoP pi` of the
permutations `pi` of the 14 points of N(a) with `permOK pi`, i.e. the hyperoctahedral
group W(B7) = 2^7 x| S7 of order 645120, acting on the 84 far vertices and commuting with
flip84.  For a list L of partner pairs the residual group is (Lean `pairOK`,
scripts/z2_cases3.py `pair_ok`)

    G(L) = { pi in W(B7) : rhoP pi maps every pair of L onto a pair of L, as flip84-orbits,
             in either order }.

For each of the twelve surviving subcases this script computes

  * |G(L2)|, L2 = [(cy0, cn_t), (y1_t, s)]: the residual group of the base CNF
    `cnfZ2b cn_t y1_t s`, together with the order of the subgroup that fixes each pinned
    orbit individually (no pair exchange);
  * |Stab(y2)| and |H| with H = { g in G(L2) : g fixes the orbit of y2 and of y3 }: the
    subgroup that maps level-3 leaves of this tree to level-3 leaves of this tree;
  * the number of H-orbits on the 1261 open leaves: two leaves in one orbit have
    isomorphic CNFs, so one SAT run would cover the whole orbit;
  * |G(L4)| for every open leaf: the residual symmetry left inside the leaf, which is the
    only symmetry that symmetry-breaking clauses could exploit;
  * the number of G(L4)-orbits on the flip84-orbits still free at that leaf: a lower
    bound for the number of children of any normalized level-4 split (the raw split has
    one child per free orbit).

It also verifies the two structural claims the measurement rests on, on a sample of
group elements:

  V1  the induced pair maps are pairwise distinct, commute with flip84, preserve K_val
      (the "shares an endpoint" graph), map each star S_a = {y : a in nePair y} onto
      S_{pi a}, and preserve the nfSpec right-hand side 2 - B_val a j - sum_c M_val a c
      B_val c j;
  V2  the maximal cliques of that graph are exactly the 14 stars (size 12) and the 280
      triangles (size 3).  Hence every automorphism of the graph permutes the 14 stars
      (they are the only maximal cliques of size > 3), so it is induced by a permutation
      of the 14 points, and it preserves the twin partition because it sends pairs of
      distinct classes to pairs of distinct classes.  So Aut = W(B7): there is no larger
      matching-preserving group to break.

Status of this script: EXPLORED (exact finite computation, not a proof).  The orders it
prints are not used by any Lean theorem.

Run:
  python3 -I scripts/z2_level3_residual_symmetry.py [--json PATH] [--subcases NAME ...]
"""

from __future__ import annotations

import argparse
import itertools
import json
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.export_z2_cubes12 import (  # noqa: E402
    CY0,
    FLIP,
    PAIRS,
    REMAINING_SUBCASE_TUPLES,
    free_reps,
    pv,
    subcase_name,
)
from scripts.export_z2_cubes_level3 import (  # noqa: E402
    compute_level3_info,
    level3_cube_is_closed,
    same_orbit,
)

IDX: Dict[Tuple[int, int], int] = {p: i for i, p in enumerate(PAIRS)}

# 42 flip84-orbits, each named by its smaller index.
ORBIT_OF: List[int] = [min(y, FLIP[y]) for y in range(84)]
ORBITS: List[int] = sorted(set(ORBIT_OF))
assert len(ORBITS) == 42
ORB_INDEX: Dict[int, int] = {o: i for i, o in enumerate(ORBITS)}


def pidx(a: int, b: int) -> int:
    return IDX[(a, b)] if a < b else IDX[(b, a)]


def rho_of(pi: Sequence[int]) -> List[int]:
    """Induced pair map `rhoP pi` on the 84 far vertices."""
    return [pidx(pi[a], pi[b]) for a, b in PAIRS]


def rho_orbits(rho: Sequence[int]) -> Tuple[int, ...]:
    """Action of `rho` on the 42 flip84-orbits, as a tuple of orbit names."""
    return tuple(ORBIT_OF[rho[o]] for o in ORBITS)


def in_orb(w: int, z: int) -> bool:
    return w == z or w == FLIP[z]


def pair_ok_ro(ro: Sequence[int], p: Tuple[int, int], q: Tuple[int, int]) -> bool:
    """`ro` sends the partner pair p onto the partner pair q, as orbits, either order."""
    ia, ib = ORB_INDEX[ORBIT_OF[p[0]]], ORB_INDEX[ORBIT_OF[p[1]]]
    c, d = ORBIT_OF[q[0]], ORBIT_OF[q[1]]
    return (ro[ia] == c and ro[ib] == d) or (ro[ia] == d and ro[ib] == c)


def w_b7() -> List[Tuple[int, ...]]:
    """All 645120 elements of W(B7) = 2^7 x| S7 as permutations of the 14 points."""
    out: List[Tuple[int, ...]] = []
    for s in itertools.permutations(range(7)):
        for e in itertools.product(range(2), repeat=7):
            out.append(tuple(2 * s[i // 2] + ((i % 2) ^ e[i // 2]) for i in range(14)))
    return out


def filter_pairset(pis: Sequence[Sequence[int]], img: Sequence[Sequence[int]],
                   verts: Sequence[int], pairs: Sequence[Tuple[int, int]],
                   ) -> List[Tuple[Tuple[int, ...], Tuple[int, ...]]]:
    """Elements whose pair map sends the pinned partner pair set onto itself.

    `img[i]` is the tuple of image orbits of `verts` under element i; `pairs` are the
    pinned partner pairs, given as pairs of far vertices.  Every pair may be exchanged
    with any other pair of the list and its two orbits may be swapped (Lean `pairOK`).
    Only the survivors get a full pair map.
    """
    vidx = {v: i for i, v in enumerate(verts)}
    pidxs = [(vidx[p[0]], vidx[p[1]]) for p in pairs]
    target = {frozenset((ORBIT_OF[p[0]], ORBIT_OF[p[1]])) for p in pairs}
    out: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
    for i, pi in enumerate(pis):
        im = img[i]
        if all(frozenset((im[a], im[b])) in target for a, b in pidxs):
            out.append((rho_orbits(rho_of(pi)), tuple(pi)))
    return out


def image_orbits(pis: Sequence[Sequence[int]], verts: Sequence[int]) -> List[Tuple[int, ...]]:
    """For each group element, the image orbits of the listed far vertices."""
    pts = [PAIRS[v] for v in verts]
    out: List[Tuple[int, ...]] = []
    for pi in pis:
        out.append(tuple(ORBIT_OF[pidx(pi[a], pi[b])] for a, b in pts))
    return out


def filter_pairs_ro(surv: Sequence[Tuple[Tuple[int, ...], Tuple[int, ...]]],
                    pairs: Sequence[Tuple[int, int]]
                    ) -> List[Tuple[int, ...]]:
    """Orbit maps whose pair set image is `pairs` (every pair onto some pair)."""
    return [ro for ro, _pi in surv
            if all(any(pair_ok_ro(ro, p, q) for q in pairs) for p in pairs)]


def fixing_orbits(ros: Sequence[Sequence[int]], verts: Sequence[int]) -> List[Sequence[int]]:
    """Elements fixing each listed orbit (as an orbit)."""
    idxs = [ORB_INDEX[ORBIT_OF[v]] for v in verts]
    return [ro for ro in ros if all(ro[i] == ORBITS[i] for i in idxs)]


def orbit_classes(ros: Sequence[Sequence[int]], targets: Sequence[int]) -> List[frozenset]:
    """Orbits of the action on a list of orbit names."""
    seen: set = set()
    classes: List[frozenset] = []
    for t in targets:
        i = ORB_INDEX[t]
        if t in seen:
            continue
        cl = frozenset({ro[i] for ro in ros} | {t})
        seen |= cl
        classes.append(cl)
    return classes


# ---------------------------------------------------------------- V1, V2 checks

def shares_endpoint_graph() -> List[int]:
    """Adjacency bitsets of K_val = 1 ("the two pairs share a point of N(a)")."""
    adj = [0] * 84
    for i in range(84):
        ai, bi = PAIRS[i]
        mask = 0
        for j in range(84):
            if i == j:
                continue
            aj, bj = PAIRS[j]
            if aj in (ai, bi) or bj in (ai, bi):
                mask |= 1 << j
        adj[i] = mask
    return adj


def maximal_cliques(adj: Sequence[int]) -> List[Tuple[int, ...]]:
    """Bron-Kerbosch with pivot."""
    out: List[Tuple[int, ...]] = []

    def bk(r: int, p: int, x: int) -> None:
        if p == 0:
            if x == 0:
                out.append(tuple(i for i in range(84) if r >> i & 1))
            return
        pu = p | x
        best, best_n = -1, -1
        u = pu
        while u:
            v = (u & -u).bit_length() - 1
            u &= u - 1
            n = bin(p & adj[v]).count("1")
            if n > best_n:
                best, best_n = v, n
        u = p & ~adj[best]
        while u:
            v = (u & -u).bit_length() - 1
            u &= u - 1
            av = adj[v]
            bk(r | (1 << v), p & av, x & av)
            p &= ~(1 << v)
            x |= 1 << v

    bk(0, (1 << 84) - 1, 0)
    return out


def star(a: int) -> frozenset:
    return frozenset(i for i in range(84) if a in PAIRS[i])


def k_val(y: int, z: int) -> int:
    """Lean `kEntry (nePair y) (nePair z)`."""
    p, q = PAIRS[y], PAIRS[z]
    if p == q:
        return 12
    return 2 - sum(1 for u in p if u in q)


def b_val(a: int, y: int) -> int:
    return 1 if a in PAIRS[y] else 0


def nf_rhs(a: int, j: int) -> int:
    """Lean `2 - B_val a j - mterm a j`."""
    twin = a ^ 1
    return 2 - b_val(a, j) - b_val(twin, j)


def verify_group(pis: Sequence[Sequence[int]]) -> Dict[str, Any]:
    """V1 on a sample of elements, V2 exhaustively on the graph."""
    adj = shares_endpoint_graph()
    stars = [star(a) for a in range(14)]
    seen: set = set()
    bad_flip = bad_k = bad_star = bad_nf = 0
    k_checked = 0
    for count, pi in enumerate(pis):
        rho = rho_of(pi)
        t = tuple(rho)
        if t in seen:
            continue
        seen.add(t)
        if any(FLIP[rho[y]] != rho[FLIP[y]] for y in range(84)):
            bad_flip += 1
        if count < 40:
            # star preservation implies K_val preservation; check the latter directly only
            # on the first few elements
            k_checked += 1
            if any(((adj[y] >> z) & 1) != ((adj[rho[y]] >> rho[z]) & 1)
                   for y in range(84) for z in range(y + 1, 84)):
                bad_k += 1
        if any(frozenset(rho[i] for i in stars[a]) != stars[pi[a]] for a in range(14)):
            bad_star += 1
        if any(nf_rhs(a, j) != nf_rhs(pi[a], rho[j]) for a in range(14) for j in range(84)):
            bad_nf += 1
    cliques = maximal_cliques(adj)
    sizes = Counter(len(c) for c in cliques)
    return {
        "elements_sampled": len(pis),
        "distinct_pair_maps": len(seen),
        "not_flip_equivariant": bad_flip,
        "not_k_val_preserving": bad_k,
        "k_val_elements_checked": k_checked,
        "not_star_preserving": bad_star,
        "nf_rhs_violations": bad_nf,
        "maximal_cliques_total": len(cliques),
        "maximal_clique_sizes": {str(k): v for k, v in sorted(sizes.items())},
        "twelve_cliques_are_the_stars":
            {c for c in cliques if len(c) == 12} == {tuple(sorted(s)) for s in stars},
        "k_val_matches_share_endpoint":
            all(((adj[y] >> z) & 1) == (1 if k_val(y, z) == 1 else 0)
                for y in range(84) for z in range(84) if y != z),
    }


# ---------------------------------------------------------------- leaf analysis

def leaf_partner_data(info: Dict[str, Any], cube_id: int) -> Tuple[int, int] | None:
    """(r2, r3) of a leaf; r3 = -1 when the leaf has no positive y3 literal."""
    lits = set(info["cubes"][cube_id])
    y2, y3 = info["y2"], info["y3"]
    hits = [k for k in info["candidates"] if pv(y2, k) in lits]
    if len(hits) != 1:
        return None
    r2 = hits[0]
    if same_orbit(r2, y3):
        return (r2, -1)
    inner = free_reps([y3, r2, y2, *info["U"]])
    hits3 = [m for m in inner if pv(y3, m) in lits]
    if len(hits3) == 1:
        return (r2, hits3[0])
    if hits3:
        raise RuntimeError(f"{info['name']} cube {cube_id}: {len(hits3)} positive y3 literals")
    return (r2, -1)


def pin_key(y2o: int, y3o: int, a: int, b: int) -> frozenset:
    """The set of the two partner pairs a leaf pins, as orbit pairs."""
    return frozenset({frozenset((y2o, a)), frozenset((y3o, b))})


def leaf_orbits(ros: Sequence[Sequence[int]], y2o: int, y3o: int,
                leaves: Sequence[Tuple[int, int]]) -> List[frozenset]:
    """Orbits of the leaves under the relabellings that keep the base pins.

    A leaf pins the partner pairs {orbit y2, orbit r2} and {orbit y3, orbit r3}.  Two
    leaves are equivalent when some `ro` maps the pin set of one onto the pin set of the
    other; `ro` need not fix the orbit of y2 or of y3, it may exchange the two pairs and
    swap the two orbits inside a pair.
    """
    keys = [pin_key(y2o, y3o, ORBIT_OF[a], ORBIT_OF[b]) for a, b in leaves]
    index: Dict[frozenset, int] = {}
    for i, k in enumerate(keys):
        assert k not in index, ("two leaves with the same pin set", leaves[i], leaves[index[k]])
        index[k] = i
    i2 = ORB_INDEX[y2o]
    i3 = ORB_INDEX[y3o]
    parent = list(range(len(leaves)))

    def find(i: int) -> int:
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    moved = 0
    for ro in ros:
        sy2, sy3 = ro[i2], ro[i3]
        for i, (a, b) in enumerate(leaves):
            k = pin_key(sy2, sy3, ro[ORB_INDEX[ORBIT_OF[a]]], ro[ORB_INDEX[ORBIT_OF[b]]])
            j = index.get(k)
            if j is None:
                continue
            if j != i:
                moved += 1
            ri, rj = find(i), find(j)
            if ri != rj:
                parent[rj] = ri
    groups: Dict[int, List[int]] = {}
    for i in range(len(leaves)):
        groups.setdefault(find(i), []).append(i)
    return [frozenset(v) for v in groups.values()]


def pair_orbits(ros: Sequence[Sequence[int]], yo: int,
                targets: Sequence[int]) -> List[frozenset]:
    """Orbits of the pairs {yo, t}, t in targets, under the orbit maps `ros`.

    Two pairs are equivalent when some element of `ros` sends one onto the other; the
    image must again contain the orbit `yo`, so only relabellings that keep `yo` inside
    the pair contribute.
    """
    keys = {frozenset((yo, t)): t for t in targets}
    assert len(keys) == len(set(targets))
    iy = ORB_INDEX[yo]
    parent = {t: t for t in targets}

    def find(t: int) -> int:
        while parent[t] != t:
            parent[t] = parent[parent[t]]
            t = parent[t]
        return t

    for ro in ros:
        sy = ro[iy]
        for t in targets:
            k = frozenset((sy, ro[ORB_INDEX[t]]))
            u = keys.get(k)
            if u is None:
                continue
            rt, ru = find(t), find(u)
            if rt != ru:
                parent[ru] = rt
    groups: Dict[int, List[int]] = {}
    for t in targets:
        groups.setdefault(find(t), []).append(t)
    return [frozenset(v) for v in groups.values()]


def analyse_subcase(surv2: Sequence[Tuple[Tuple[int, ...], Tuple[int, ...]]],
                    c: Tuple[int, int, int]) -> Dict[str, Any]:
    n, y1, s = c
    info = compute_level3_info(c)
    y2, y3 = info["y2"], info["y3"]
    used = info["U"]
    ros2 = sorted({ro for ro, _pi in surv2})
    strict = sorted(set(fixing_orbits(ros2, [CY0, n, y1, s])))
    H_y2 = sorted(set(fixing_orbits(ros2, [y2])))
    H = sorted(set(fixing_orbits(H_y2, [y3])))
    cand = info["candidates"]
    pinned_orbits = {ORBIT_OF[v] for v in used}
    y2o, y3o = ORBIT_OF[y2], ORBIT_OF[y3]
    free_after_y2 = [o for o in ORBITS if o not in pinned_orbits and o != y2o]

    leaves: List[Tuple[int, int]] = []
    leaf_ids: List[int] = []
    solo: List[Tuple[int, int]] = []
    for cube_id in range(len(info["cubes"])):
        if level3_cube_is_closed(cube_id):
            continue
        d = leaf_partner_data(info, cube_id)
        if d is None:
            continue
        if d[1] == -1:
            # the partner of y2 is the orbit of y3: the tree stops, no y3 pair is pinned
            solo.append((cube_id, d[0]))
            continue
        leaves.append(d)
        leaf_ids.append(cube_id)
    assert len(leaves) == 1260, (info["name"], len(leaves))
    assert len(solo) == 1, (info["name"], solo)
    orbs = leaf_orbits(ros2, y2o, y3o, leaves)
    sizes = Counter(len(o) for o in orbs)

    cand_classes = pair_orbits(ros2, y2o, [ORBIT_OF[k] for k in cand])
    stab_hist: Counter = Counter()
    lvl4_raw = 0
    lvl4_orbits = 0
    per_leaf: List[Dict[str, Any]] = []
    leaf_stab: List[int] = []
    for cid, (r2, r3) in zip(leaf_ids, leaves):
        g4 = sorted(set(filter_pairs_ro(surv2, [(CY0, n), (y1, s), (y2, r2), (y3, r3)])))
        stab_hist[len(g4)] += 1
        leaf_stab.append(len(g4))
        still_free = [o for o in free_after_y2 if o not in {ORBIT_OF[r2], y3o, ORBIT_OF[r3]}]
        ncls = len(orbit_classes(g4, still_free))
        lvl4_raw += len(still_free)
        lvl4_orbits += ncls
        per_leaf.append({"cube_id": cid, "r2": r2, "r3": r3, "G_L4": len(g4),
                         "free_orbits": len(still_free), "free_orbit_classes": ncls})
    for cid, r2 in solo:
        g3 = sorted(set(filter_pairs_ro(surv2, [(CY0, n), (y1, s), (y2, r2)])))
        stab_hist[len(g3)] += 1
        still_free = [o for o in free_after_y2 if o not in {ORBIT_OF[r2], y3o}]
        ncls = len(orbit_classes(g3, still_free))
        lvl4_raw += len(still_free)
        lvl4_orbits += ncls
        per_leaf.append({"cube_id": cid, "r2": r2, "r3": None, "G_L4": len(g3),
                         "free_orbits": len(still_free), "free_orbit_classes": ncls})

    # best internal symmetry available inside each equivalence class of leaves: a
    # canonical representative may be chosen to maximize it
    orbit_max: Counter = Counter()
    for o in orbs:
        orbit_max[max(leaf_stab[i] for i in o)] += 1

    # what a redesigned level-3 split could get: best y2 by |Stab(y2)|, then fewest classes
    best = None
    for o in free_after_y2:
        hh = sorted(set(fixing_orbits(ros2, [o])))
        cl = pair_orbits(ros2, o, [x for x in free_after_y2 if x != o])
        key = (-len(hh), len(cl), o)
        if best is None or key < best[0]:
            best = (key, o, len(hh), len(cl))

    return {
        "subcase": info["name"],
        "tuple": [n, y1, s],
        "cn_pair": list(PAIRS[n]),
        "s_pair": list(PAIRS[s]),
        "y2": y2, "y2_pair": list(PAIRS[y2]),
        "y3": y3, "y3_pair": list(PAIRS[y3]),
        "G_L2_order_point_perms": len(surv2),
        "G_L2_order_on_orbits": len(ros2),
        "G_L2_strict_order_on_orbits": len(strict),
        "Stab_y2_order": len(H_y2),
        "H_order": len(H),
        "level3_children_raw": len(cand),
        "level3_children_normalized": len(cand_classes),
        "open_leaves": len(leaves) + len(solo),
        "open_leaves_two_pairs": len(leaves),
        "leaf_orbits": len(orbs),
        "leaf_orbit_size_histogram": {str(k): v for k, v in sorted(sizes.items())},
        "G_L4_order_histogram": {str(k): v for k, v in sorted(stab_hist.items())},
        "orbit_max_G_L4_histogram": {str(k): v for k, v in sorted(orbit_max.items())},
        "orbit_max_G_L4_ge_16": sum(v for k, v in orbit_max.items() if k >= 16),
        "orbit_max_G_L4_ge_32": sum(v for k, v in orbit_max.items() if k >= 32),
        "level4_raw_children_total": lvl4_raw,
        "level4_free_orbit_classes_total": lvl4_orbits,
        "best_redesigned_y2": {"y2": best[1], "pair": list(PAIRS[best[1]]),
                               "Stab_order": best[2], "classes": best[3]},
        "leaves": per_leaf,
    }


def main(argv: Sequence[str] | None = None) -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--json", type=Path, default=None)
    ap.add_argument("--subcases", nargs="*", default=None)
    ap.add_argument("--verify-sample", type=int, default=1500)
    ap.add_argument("--skip-verify", action="store_true")
    ap.add_argument("--no-leaves", action="store_true",
                    help="drop the per-leaf records from the JSON")
    args = ap.parse_args(argv)

    t0 = time.time()
    pis = w_b7()
    assert len(pis) == 645120, len(pis)
    report: Dict[str, Any] = {
        "status": "EXPLORED (exact finite computation, not a proof)",
        "group": "W(B7) = 2^7 x| S7 acting on the 14 points of N(a)",
        "group_order": len(pis),
        "python": sys.version.split()[0],
    }
    if not args.skip_verify:
        k = args.verify_sample
        sample = list(pis[:k]) + list(pis[len(pis) // 2:len(pis) // 2 + k]) + list(pis[-k:])
        report["verification"] = verify_group(sample)

    chosen = REMAINING_SUBCASE_TUPLES
    if args.subcases:
        chosen = [c for c in chosen if subcase_name(c) in set(args.subcases)]

    # one pass over W(B7) per subcase; the image orbits of every pinned vertex are
    # precomputed once, so the per-subcase filter only reads them
    infos = {subcase_name(c): compute_level3_info(c) for c in chosen}
    verts = sorted({v for c in chosen for v in
                    (CY0, c[0], c[1], c[2], infos[subcase_name(c)]["y2"],
                     infos[subcase_name(c)]["y3"])})
    img = image_orbits(pis, verts)
    report["pinned_vertices"] = verts

    rows = []
    for c in chosen:
        n, y1, s = c
        surv2 = filter_pairset(pis, img, verts, [(CY0, n), (y1, s)])
        r = analyse_subcase(surv2, c)
        if args.no_leaves:
            r.pop("leaves")
        rows.append(r)
        print(f"{r['subcase']}: |G(L2)|={r['G_L2_order_on_orbits']} "
              f"|Stab y2|={r['Stab_y2_order']} |H|={r['H_order']} "
              f"leaves={r['open_leaves']} classes={r['leaf_orbits']} "
              f"[{time.time() - t0:.1f}s]", flush=True)
    report["subcases"] = rows

    hdr = (f"{'subcase':<10} {'|G(L2)|':>8} {'strict':>7} {'|Stab y2|':>10} {'|H|':>5} "
           f"{'l3 raw':>7} {'l3 norm':>8} {'leaves':>7} {'classes':>8} "
           f"{'l4 raw':>8} {'l4 cls':>7} {'omax>=16':>9} {'omax>=32':>9}")
    print()
    print(hdr)
    print("-" * len(hdr))
    for r in rows:
        print(f"{r['subcase']:<10} {r['G_L2_order_on_orbits']:>8} "
              f"{r['G_L2_strict_order_on_orbits']:>7} "
              f"{r['Stab_y2_order']:>10} {r['H_order']:>5} {r['level3_children_raw']:>7} "
              f"{r['level3_children_normalized']:>8} {r['open_leaves']:>7} "
              f"{r['leaf_orbits']:>8} {r['level4_raw_children_total']:>8} "
              f"{r['level4_free_orbit_classes_total']:>7} "
              f"{r['orbit_max_G_L4_ge_16']:>9} {r['orbit_max_G_L4_ge_32']:>9}")
    tot = {k: sum(r[k] for r in rows) for k in
           ("open_leaves", "leaf_orbits", "level4_raw_children_total",
            "level4_free_orbit_classes_total")}
    print(f"totals: open leaves {tot['open_leaves']}, "
          f"equivalence classes {tot['leaf_orbits']}, "
          f"level-4 raw children {tot['level4_raw_children_total']}, "
          f"level-4 free-orbit classes {tot['level4_free_orbit_classes_total']}")

    hist: Counter = Counter()
    omax: Counter = Counter()
    for r in rows:
        for k, v in r["G_L4_order_histogram"].items():
            hist[int(k)] += v
        for k, v in r["orbit_max_G_L4_histogram"].items():
            omax[int(k)] += v
    print("|G(L4)| over all open leaves (order : number of leaves):")
    for k in sorted(hist):
        print(f"  {k:>8} : {hist[k]}")
    n = sum(hist.values())
    acc = 0
    med = None
    for k in sorted(hist):
        acc += hist[k]
        if med is None and acc * 2 >= n:
            med = k
    print(f"  median |G(L4)| = {med} over {n} open leaves")
    print("best |G(L4)| available inside each leaf orbit (order : number of orbits):")
    for k in sorted(omax):
        print(f"  {k:>8} : {omax[k]}")
    if "verification" in report:
        print("verification:")
        for k, v in report["verification"].items():
            print(f"  {k}: {v}")
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(report, indent=1) + "\n", encoding="utf-8")
        print(f"wrote {args.json}")
    print(f"elapsed {time.time() - t0:.1f} s")


if __name__ == "__main__":
    main()
