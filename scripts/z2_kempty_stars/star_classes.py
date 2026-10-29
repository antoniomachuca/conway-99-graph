#!/usr/bin/env python3
r"""
scripts/z2_kempty_stars/star_classes.py

Requirement R1: Canonical Star-Orbit Enumeration for K = empty (Cube 0)
under the edge-0 stabilizer G_0 in 2^7 \rtimes S_7.

The symmetry-breaking star-orbit decomposition for K = \emptyset (Cube 0) decomposes
the full automorphism group Aut(K = \emptyset) = 2^7 \rtimes S_7 (645,120 automorphisms)
by fixing the reference edge 0 in the 7 matching edges 7K_2 of N(a).

Mathematical Specification:
1. Edge 0 connects {0, 1}. The remaining 12 vertices N_0 = {2, ..., 13} group into
   6 matching edges E_1, ..., E_6 (indexed 0..5 in local coordinates {0, ..., 11}).
2. A star configuration consists of a pair of fixed-point-free involutions (\mu_0, \tilde{\nu}_0)
   on N_0 (each matching has 11!! = 10,395 possibilities).
3. For base {0, j} (j \in {1..6}), Q(o, mate o) = [\mu_0(2j) = 2j+1] + [\tilde{\nu}_0(2j) = 2j+1].
   A common twin pair occurs when both terms equal 1, which forces Q(o, mate o) = 2 (kind-2 edge).
   Under K = \emptyset, all kind-2 edges are strictly prohibited.
4. Filtering out all pairs with at least one common twin pair leaves exactly 102,858,880 valid pairs.
5. The stabilizer of edge 0 is G_0 = (\mathbb{Z}_2)^6 \rtimes S_6 of order 2^6 \times 6! = 46,080.
6. The Mackey two-step orbit-stabilizer algorithm partitions the surviving space into exactly
   3,132 canonical star classes with total orbit element sum \sum |orbit| = 102,858,880.
"""
from dataclasses import dataclass
from typing import Any, Dict, Iterator, List, Optional, Set, Tuple, Union
import collections
import itertools
import time

BASE_PAIRS: Tuple[Tuple[int, int], ...] = tuple((2 * j, 2 * j + 1) for j in range(6))
BASE_TWIN: Tuple[int, ...] = tuple((x ^ 1) for x in range(12))


def generate_matchings(n: int = 12) -> List[Tuple[Tuple[int, int], ...]]:
    """Enumerate all (n-1)!! perfect matchings on n vertices as sorted pair tuples.

    Each pair (u, v) satisfies u < v, and pairs are sorted by first element.
    For n = 12, returns exactly 11!! = 10,395 matchings.
    """
    if n % 2 != 0:
        raise ValueError(f"n must be even, got {n}")

    def _recurse(remaining: Tuple[int, ...]) -> List[List[Tuple[int, int]]]:
        if not remaining:
            return [[]]
        first = remaining[0]
        res: List[List[Tuple[int, int]]] = []
        for i, other in enumerate(remaining[1:], 1):
            rest = remaining[1:i] + remaining[i + 1:]
            for sub in _recurse(rest):
                res.append([(first, other)] + sub)
        return res

    raw = _recurse(tuple(range(n)))
    return [tuple(sorted((min(u, v), max(u, v)) for u, v in m)) for m in raw]


def matching_to_perm(m: Union[Tuple[Tuple[int, int], ...], List[Tuple[int, int]]]) -> Tuple[int, ...]:
    """Convert matching of pairs on {0, ..., 11} to an involution permutation 12-tuple."""
    p = [0] * 12
    for u, v in m:
        p[u] = v
        p[v] = u
    return tuple(p)


def perm_to_matching(p: Tuple[int, ...]) -> Tuple[Tuple[int, int], ...]:
    """Convert an involution permutation 12-tuple to a canonical pair tuple."""
    pairs = []
    for u in range(12):
        v = p[u]
        if u < v:
            pairs.append((u, v))
    return tuple(sorted(pairs))


def find_twin_edges(m: Union[Tuple[int, ...], Tuple[Tuple[int, int], ...], List[Tuple[int, int]]]) -> Set[int]:
    """Return edge indices j in {0, ..., 5} where matching m pairs (2j, 2j+1)."""
    if m and isinstance(m[0], tuple):
        # pair format
        pair_set = set(m)
        return {j for j in range(6) if (2 * j, 2 * j + 1) in pair_set}
    # permutation tuple format
    return {j for j in range(6) if m[2 * j] == 2 * j + 1}


def get_g0_generators() -> List[Tuple[int, ...]]:
    """Return the 11 canonical generators of G_0 = (Z_2)^6 \rtimes S_6.

    - 5 adjacent transpositions in S_6: swapping edge j and j+1 (j = 0..4).
    - 6 twin flips in (Z_2)^6: swapping 2j and 2j+1 for edge j (j = 0..5).
    """
    gens: List[Tuple[int, ...]] = []

    # 5 adjacent edge transpositions: swap edge j and j+1
    for j in range(5):
        p = list(range(12))
        p[2 * j], p[2 * (j + 1)] = p[2 * (j + 1)], p[2 * j]
        p[2 * j + 1], p[2 * (j + 1) + 1] = p[2 * (j + 1) + 1], p[2 * j + 1]
        gens.append(tuple(p))

    # 6 twin flips: swap 2j and 2j+1
    for j in range(6):
        p = list(range(12))
        p[2 * j], p[2 * j + 1] = p[2 * j + 1], p[2 * j]
        gens.append(tuple(p))

    return gens


def build_group_g0() -> List[Tuple[int, ...]]:
    r"""Construct all 46,080 permutations of G_0 = C_2 \wr S_6 on {0, ..., 11}."""
    perms: List[Tuple[int, ...]] = []
    for p in itertools.permutations(range(6)):
        for fl in itertools.product((0, 1), repeat=6):
            pmap = [2 * p[x // 2] + ((x % 2) ^ fl[x // 2]) for x in range(12)]
            perms.append(tuple(pmap))
    return perms


def act(g: Tuple[int, ...], m: Tuple[int, ...]) -> Tuple[int, ...]:
    r"""Conjugation action of permutation g on matching m: g . m = g \circ m \circ g^{-1}."""
    res = [0] * 12
    for u in range(12):
        res[g[u]] = g[m[u]]
    return tuple(res)


def cycle_partition(m: Tuple[int, ...]) -> Tuple[int, ...]:
    """Cycle partition of alternating cycles between matching m and the base matching."""
    vis: Set[int] = set()
    cycles: List[int] = []
    for j in range(6):
        start = 2 * j
        if start in vis:
            continue
        cur = start
        length = 0
        while cur not in vis:
            vis.add(cur)
            vis.add(BASE_TWIN[cur])
            nxt = BASE_TWIN[m[cur]]
            length += 1
            cur = nxt
        cycles.append(length)
    return tuple(sorted(cycles, reverse=True))


@dataclass(frozen=True)
class StarClass:
    """Canonical representative of an edge-0 star orbit under G_0."""

    class_id: int
    partition: Tuple[int, ...]
    mu_canon: Tuple[int, ...]
    nu_canon: Tuple[int, ...]
    mu_pairs: Tuple[Tuple[int, int], ...]
    nu_pairs: Tuple[Tuple[int, int], ...]
    stab_order: int
    orbit_size: int
    kind0_count: int
    kind1_count: int

    @property
    def full_orbit_size(self) -> int:
        return self.orbit_size

    def __getitem__(self, item: str) -> Any:
        return getattr(self, item)


class StarClassEnumerator:
    """Production-grade enumerator for canonical star classes under G_0."""

    _cached_classes: Optional[List[StarClass]] = None

    @classmethod
    def enumerate_canonical_classes(cls, use_cache: bool = True) -> List[StarClass]:
        if use_cache and cls._cached_classes is not None:
            return cls._cached_classes

        raw_matchings = generate_matchings(12)
        matchings_perm = [matching_to_perm(m) for m in raw_matchings]
        group_g0 = build_group_g0()

        # Classify matchings into 11 branches (integer partitions of 6)
        branches: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = collections.defaultdict(list)
        for m in matchings_perm:
            branches[cycle_partition(m)].append(m)

        classes: List[StarClass] = []
        total_valid_pairs = 0
        total_orbit_elements = 0

        for part in sorted(branches.keys()):
            rep_mu = branches[part][0]
            stab = [g for g in group_g0 if act(g, rep_mu) == rep_mu]
            mu_orbit_size = len(branches[part])

            # Twin pairs of rep_mu: edges j where rep_mu(2j) == 2j+1
            mu_twins = find_twin_edges(rep_mu)

            # Filter nu with no common twin pair with rep_mu
            valid_nu = [nu for nu in matchings_perm if not any(nu[2 * j] == 2 * j + 1 for j in mu_twins)]
            total_valid_pairs += mu_orbit_size * len(valid_nu)

            # Partition valid_nu into orbits under stab
            seen: Set[Tuple[int, ...]] = set()
            for nu in valid_nu:
                if nu in seen:
                    continue
                orb: Set[Tuple[int, ...]] = set()
                for g in stab:
                    orb.add(act(g, nu))
                seen |= orb

                # Canonical representative for nu: lexicographically smallest
                nu_canon = min(orb)
                nu_orbit_size = len(orb)
                full_orbit_size = mu_orbit_size * nu_orbit_size
                total_orbit_elements += full_orbit_size

                # Stabilizer order of the pair (rep_mu, nu_canon) in G_0
                # By orbit-stabilizer theorem: |G_0| / full_orbit_size
                stab_order = 46080 // full_orbit_size

                # Edge kinds at edge 0:
                n1 = sum(int(rep_mu[2 * j] == 2 * j + 1) + int(nu_canon[2 * j] == 2 * j + 1) for j in range(6))
                n0 = 6 - n1

                sc = StarClass(
                    class_id=len(classes),
                    partition=part,
                    mu_canon=rep_mu,
                    nu_canon=nu_canon,
                    mu_pairs=perm_to_matching(rep_mu),
                    nu_pairs=perm_to_matching(nu_canon),
                    stab_order=stab_order,
                    orbit_size=full_orbit_size,
                    kind0_count=n0,
                    kind1_count=n1,
                )
                classes.append(sc)

        assert len(classes) == 3132, f"Expected 3132 classes, got {len(classes)}"
        assert total_valid_pairs == 102858880, f"Expected 102858880 valid pairs, got {total_valid_pairs}"
        assert total_orbit_elements == 102858880, f"Expected 102858880 orbit elements, got {total_orbit_elements}"

        if use_cache:
            cls._cached_classes = classes
        return classes


def enumerate_canonical_star_classes(use_cache: bool = True) -> List[StarClass]:
    """Public API: returns the 3,132 canonical star classes for K = empty (Cube 0)."""
    return StarClassEnumerator.enumerate_canonical_classes(use_cache=use_cache)


def verify_orbit_sum(classes: List[StarClass]) -> bool:
    """Confirm sum of orbit sizes equals exactly 102,858,880."""
    return sum(sc.orbit_size for sc in classes) == 102858880


def main():
    t0 = time.time()
    classes = enumerate_canonical_star_classes(use_cache=False)
    elapsed = time.time() - t0
    print(f"Enumeration completed in {elapsed:.3f} s.")
    print(f"Total canonical star classes: {len(classes)}")
    total_orbit = sum(sc.orbit_size for sc in classes)
    print(f"Total orbit elements: {total_orbit}")
    assert verify_orbit_sum(classes)
    print("ALL CHECKS PASSED DETERMINISTICALLY.")


if __name__ == "__main__":
    main()
