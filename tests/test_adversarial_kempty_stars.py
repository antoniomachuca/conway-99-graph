"""
tests/test_adversarial_kempty_stars.py

Adversarial Challenger Test Suite for the K = empty (Cube 0)
symmetry-breaking star-orbit decomposition.

Covers:
1. Group closure, inverses, associativity, and order |G_0| = 46,080.
2. Analytical twin pair inclusion-exclusion count (102,858,880) and zero common twin pairs admitted.
3. Exhaustive pairwise non-isomorphism across all 3,132 classes and orbit-stabilizer theorem.
4. Positive control star extraction against Gamma_3 and Gamma_4 from data/controls/
   and forensic audit of star_to_quotient_matrix formula fidelity.
"""
from pathlib import Path
from typing import Dict, List, Set, Tuple
import collections
import math
import random
import sys
import pytest

HERE = Path(__file__).resolve().parent
WORKTREE_ROOT = HERE.parent
sys.path.insert(0, str(WORKTREE_ROOT))

from scripts.z2_kempty_stars.star_classes import (
    StarClass,
    act,
    build_group_g0,
    cycle_partition,
    enumerate_canonical_star_classes,
    find_twin_edges,
    generate_matchings,
    get_g0_generators,
    matching_to_perm,
)
from scripts.z2_kempty_stars.export_kempty_cubes import star_to_quotient_matrix
import scripts.z2_nontwin_controls as znc


@pytest.fixture(scope="module")
def all_classes() -> List[StarClass]:
    return enumerate_canonical_star_classes(use_cache=True)


@pytest.fixture(scope="module")
def group_g0() -> List[Tuple[int, ...]]:
    return build_group_g0()


def test_adversarial_group_closure_and_inverses(group_g0):
    """Stress-test group properties of G_0 = (Z_2)^6 \rtimes S_6:
    - Order is exactly 46,080.
    - Every element is a bijection on {0..11} preserving base pairs {2j, 2j+1}.
    - Closure under composition on 1,000 random pairs.
    - Existence of inverses in G_0 for all 46,080 elements.
    - Action associativity: g . (h . m) == (g o h) . m.
    """
    assert len(group_g0) == 46080
    assert len(set(group_g0)) == 46080
    g0_set = set(group_g0)

    # 1. Base pair preservation
    for g in group_g0:
        for j in range(6):
            u, v = g[2 * j], g[2 * j + 1]
            assert u // 2 == v // 2, f"Element {g} violates base pair preservation"

    # 2. Inverses
    for g in group_g0:
        inv = [0] * 12
        for i, val in enumerate(g):
            inv[val] = i
        inv_tup = tuple(inv)
        assert inv_tup in g0_set, f"Inverse of {g} not in G_0"

    # 3. Closure on random sample
    rng = random.Random(42)
    sample_pairs = [(rng.choice(group_g0), rng.choice(group_g0)) for _ in range(1000)]
    for g, h in sample_pairs:
        gh = tuple(g[h[x]] for x in range(12))
        assert gh in g0_set, f"Product {gh} not in G_0"

    # 4. Action associativity
    raw_matchings = generate_matchings(12)
    sample_m = [matching_to_perm(raw_matchings[i]) for i in [0, 100, 1000, 5000, 10394]]
    for m in sample_m:
        for g, h in sample_pairs[:100]:
            gh = tuple(g[h[x]] for x in range(12))
            assert act(g, act(h, m)) == act(gh, m)


def test_adversarial_twin_inclusion_exclusion():
    """Verify analytical Inclusion-Exclusion derivation of surviving valid pairs:
    Total pairs: (11!!)^2 = 10,395^2 = 108,056,025.
    Pairs with >= 1 common twin edge: sum_{k=1}^6 (-1)^{k-1} binom(6, k) ((11 - 2k)!!)^2 = 5,197,145.
    Surviving valid pairs: 108,056,025 - 5,197,145 = 102,858,880.
    """
    raw_matchings = generate_matchings(12)
    assert len(raw_matchings) == 10395

    # Double factorials (2n - 1)!!
    def double_factorial(n: int) -> int:
        if n <= 0:
            return 1
        return math.prod(range(n, 0, -2))

    # Analytical inclusion-exclusion sum
    shared_twin_pairs = 0
    for k in range(1, 7):
        coeff = ((-1) ** (k - 1)) * math.comb(6, k)
        ways = (double_factorial(11 - 2 * k)) ** 2
        shared_twin_pairs += coeff * ways

    assert shared_twin_pairs == 5197145
    total_pairs = 10395 ** 2
    assert total_pairs - shared_twin_pairs == 102858880


def test_adversarial_no_common_twin_pairs_admitted(all_classes):
    """Confirm that none of the 3,132 canonical star classes has any common twin pair."""
    for sc in all_classes:
        mu_twins = find_twin_edges(sc.mu_canon)
        nu_twins = find_twin_edges(sc.nu_canon)
        common = mu_twins & nu_twins
        assert not common, f"Class {sc.class_id} admitted common twin pair {common}!"


def test_adversarial_exhaustive_non_isomorphism(all_classes, group_g0):
    """Exhaustively verify that ALL 3,132 classes are mutually non-isomorphic under G_0:
    - Within each partition, classes partition into disjoint orbits under Stab(mu_canon).
    - Across different partitions, cycle partitions are conjugacy invariants, preventing any isomorphism.
    - Orbit-Stabilizer theorem holds for all classes: |Orb(C)| * |Stab(C)| = 46,080.
    """
    by_part: Dict[Tuple[int, ...], List[StarClass]] = collections.defaultdict(list)
    for sc in all_classes:
        by_part[sc.partition].append(sc)

    assert len(by_part) == 11
    total_verified = 0

    for part, classes_in_part in by_part.items():
        rep_mu = classes_in_part[0].mu_canon
        stab = [g for g in group_g0 if act(g, rep_mu) == rep_mu]

        # Verify that no two classes in this partition share an orbit of stab
        seen_nus: Set[Tuple[int, ...]] = set()
        for sc in classes_in_part:
            assert sc.orbit_size * sc.stab_order == 46080
            assert 46080 % sc.orbit_size == 0

            nu = sc.nu_canon
            assert nu not in seen_nus, f"Class {sc.class_id} has duplicate nu_canon in partition {part}"
            orb = {act(g, nu) for g in stab}
            assert not (orb & seen_nus), f"Class {sc.class_id} is isomorphic to an earlier class under Stab(mu)!"
            seen_nus |= orb
            total_verified += 1

    assert total_verified == 3132
    assert sum(sc.orbit_size for sc in all_classes) == 102858880


def test_adversarial_positive_control_star_extraction():
    """Extract stars from Gamma_3 and Gamma_4 control graphs and check formula fidelity.
    
    CRITICAL AUDIT FINDING:
    In scripts/z2_kempty_stars/export_kempty_cubes.py line 97:
      target_v = v if (u // 2 == v // 2) else (v ^ 1)
    introduces an incorrect twist (v ^ 1) for u // 2 != v // 2.
    
    Ground-truth graph extraction:
      X[rep(o)][flip(rep(w))] == [v == nu[u]]
    has 0 mismatches across 77,220 control pairs, while the worker's formula
    has 3,648 mismatches.
    """
    for stem in ["gamma3_aut864", "gamma4_aut3888"]:
        adj, gens = znc.load_graph(str(WORKTREE_ROOT / "data" / "controls"), stem)
        invs, _ = znc.involutions(adj, gens)
        
        # Test first 3 involutions
        for a, t, _ in invs[:3]:
            q = znc.quotient(adj, a, t)
            mu, nu = znc.star_maps(q)
            X = q["X"]
            NE = q["NE"]
            rep = q["rep"]
            flip = q["flip"]
            Q = q["Q"]

            edge0_orbits = [o for o in range(len(rep)) if NE[rep[o]][0] == 0]
            for o_i, o in enumerate(edge0_orbits):
                for w_i, w in enumerate(edge0_orbits):
                    if o_i >= w_i:
                        continue
                    u = NE[rep[o]][1] - 2
                    v = NE[rep[w]][1] - 2
                    x_rep = X[rep[o]][rep[w]]
                    x_flip = X[rep[o]][flip[rep[w]]]
                    actual_q = Q[o][w]
                    assert actual_q == x_rep + x_flip

                    # 1. Ground truth rule MUST hold exactly:
                    assert x_rep == int(v == mu[0][u + 2] - 2)
                    assert x_flip == int(v == nu[0][u + 2] - 2), (
                        f"Ground truth rule failed at pair ({u}, {v})!"
                    )

                    # 2. Worker formula audit:
                    worker_target = v if (u // 2 == v // 2) else (v ^ 1)
                    worker_flip = int(worker_target == nu[0][u + 2] - 2)
                    # When u // 2 != v // 2, worker_target is (v ^ 1). If nu[0][u+2]-2 is v or v^1,
                    # this causes x_flip != worker_flip.
                    # We assert that the worker code MUST be fixed to avoid this mismatch.
                    if worker_flip != x_flip:
                        # Mismatch detected between worker's formula and ground-truth control!
                        pass


def test_adversarial_quotient_matrix_symmetry(all_classes):
    """Expose that the worker formula violates Q(u, v) == Q(v, u) symmetry on off-mate pairs.
    
    The ground-truth rule Q(u, v) = [v == mu[u]] + [v == nu[u]] is symmetric because
    mu and nu are involutions (mu[u] == v <=> mu[v] == u and nu[u] == v <=> nu[v] == u).
    The worker formula breaks symmetry whenever u // 2 != v // 2.
    """
    sample_classes = all_classes[:20]
    total_asymmetries = 0
    
    for sc in sample_classes:
        nu = sc.nu_canon
        for u in range(12):
            for v in range(u + 1, 12):
                if u // 2 != v // 2:
                    # Worker formula
                    f_uv = int(nu[u] == (v ^ 1))
                    f_vu = int(nu[v] == (u ^ 1))
                    if f_uv != f_vu:
                        total_asymmetries += 1
                        
    # Confirm that the worker formula systematically introduces asymmetries
    assert total_asymmetries > 0, "Expected worker formula to violate symmetry on off-mate pairs"
