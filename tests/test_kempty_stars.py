"""
tests/test_kempty_stars.py

Comprehensive deterministic test suite for the K = empty (Cube 0)
symmetry-breaking star-orbit decomposition across:
- Group action and generators of G_0 = (Z_2)^6 \rtimes S_6 (|G_0| = 46,080).
- Common twin pair filtering (exactly 102,858,880 surviving pairs).
- Mackey orbit-stabilizer partition completeness (3,132 canonical classes, orbit sum 102,858,880).
- Pairwise non-isomorphism across representatives.
- Positive control star extraction on Gamma3 and Gamma4 non-twin edges.
- DIMACS subcube compliance (clause counts, variable ranges, unit clause consistency).
- Benchmark harness execution and metric parsing.
"""
from pathlib import Path
from typing import Dict, List, Set, Tuple
import collections
import os
import sys
import tempfile
import pytest

# Ensure repository root is on sys.path
HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent
sys.path.insert(0, str(REPO_ROOT))

from scripts.z2_kempty_stars.star_classes import (
    StarClass,
    StarClassEnumerator,
    act,
    build_group_g0,
    cycle_partition,
    enumerate_canonical_star_classes,
    find_twin_edges,
    generate_matchings,
    get_g0_generators,
    matching_to_perm,
    perm_to_matching,
    verify_orbit_sum,
)
from scripts.z2_kempty_stars.export_kempty_cubes import (
    b_var,
    ensure_base_cnf,
    export_subcube,
    k_empty_units,
    p_var,
    pair_idx,
    star_to_quotient_matrix,
    star_to_unit_clauses,
)
from scripts.z2_kempty_stars.benchmark_sample import (
    BenchmarkResult,
    LOCAL_CADICAL,
    parse_cadical_stdout,
    run_cadical,
    sample_diverse_classes,
)
from scripts.z2_kempty_algebra.harness import load_controls
import scripts.z2_nontwin_controls as znc


@pytest.fixture(scope="module")
def all_classes() -> List[StarClass]:
    """Precompute all 3,132 canonical star classes once for the test session."""
    return enumerate_canonical_star_classes(use_cache=True)


def test_group_order_and_generators():
    """Verify group order 46,080 and that the 11 generators generate the full group."""
    # 1. Full group construction
    g0 = build_group_g0()
    assert len(g0) == 46080
    assert len(set(g0)) == 46080

    # 2. Generator set
    gens = get_g0_generators()
    assert len(gens) == 11

    # 3. BFS closure generation from 11 generators
    def compose(p1: Tuple[int, ...], p2: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple(p1[x] for x in p2)

    identity = tuple(range(12))
    seen = {identity}
    queue = collections.deque([identity])

    while queue:
        cur = queue.popleft()
        for g in gens:
            nxt = compose(g, cur)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)

    assert len(seen) == 46080
    assert seen == set(g0)


def test_common_twin_pair_filtering():
    """Verify twin pair distribution on 10,395 matchings and 102,858,880 surviving pairs."""
    raw_matchings = generate_matchings(12)
    assert len(raw_matchings) == 10395

    matchings_perm = [matching_to_perm(m) for m in raw_matchings]
    twin_dist: Dict[int, int] = collections.Counter()
    mask_counts: Dict[int, int] = collections.Counter()

    for m in matchings_perm:
        twins = find_twin_edges(m)
        twin_dist[len(twins)] += 1
        mask = sum(1 << j for j in twins)
        mask_counts[mask] += 1

    # Known distribution of twin edges for 11!! matchings
    expected_dist = {0: 6040, 1: 3264, 2: 900, 3: 160, 4: 30, 6: 1}
    assert dict(twin_dist) == expected_dist
    assert sum(twin_dist.values()) == 10395

    # Count valid pairs with no common twin pair via disjoint bitmasks
    total_valid = sum(
        c1 * c2
        for m1, c1 in mask_counts.items()
        for m2, c2 in mask_counts.items()
        if not (m1 & m2)
    )

    assert total_valid == 102858880


def test_orbit_stabilizer_completeness(all_classes):
    """Verify 3,132 canonical classes, orbit sum 102,858,880, and orbit-stabilizer theorem."""
    assert len(all_classes) == 3132
    assert verify_orbit_sum(all_classes)

    total_orbit_elements = sum(sc.orbit_size for sc in all_classes)
    assert total_orbit_elements == 102858880

    for sc in all_classes:
        # |Orb(sc)| * |Stab(sc)| == 46,080
        assert sc.orbit_size * sc.stab_order == 46080
        assert 46080 % sc.orbit_size == 0
        assert sc.kind0_count + sc.kind1_count == 6
        assert 0 <= sc.kind0_count <= 6
        assert 0 <= sc.kind1_count <= 6


def test_pairwise_non_isomorphism(all_classes):
    """Verify that canonical representatives in the same partition branch are non-isomorphic under G_0."""
    group_g0 = build_group_g0()

    # Group classes by partition
    by_part: Dict[Tuple[int, ...], List[StarClass]] = collections.defaultdict(list)
    for sc in all_classes:
        by_part[sc.partition].append(sc)

    # 11 distinct partitions of 6
    assert len(by_part) == 11

    # Sample representatives within each partition
    for part, classes_in_part in by_part.items():
        rep_mu = classes_in_part[0].mu_canon
        stab = [g for g in group_g0 if act(g, rep_mu) == rep_mu]

        # Sample up to 10 classes in this partition
        sample = classes_in_part[:10]
        for i in range(len(sample)):
            for j in range(i + 1, len(sample)):
                nu1 = sample[i].nu_canon
                nu2 = sample[j].nu_canon
                # Ensure no g in stab maps nu1 to nu2
                assert all(act(g, nu1) != nu2 for g in stab), (
                    f"Class {sample[i].class_id} and {sample[j].class_id} "
                    f"in partition {part} are isomorphic under stab!"
                )


def test_positive_control_star_extraction(all_classes):
    """Comprehensive ground-truth verification of star_to_quotient_matrix against positive controls:
    1. Extracts star maps across all 108 involutions of Gamma3 and Gamma4 controls.
    2. Verifies exact agreement with star_to_quotient_matrix on Edge 0 (20,520 pairs, 0 mismatches).
    3. Verifies exact agreement with ground-truth formula across all 77,220 edge pairs (0 mismatches).
    4. Verifies matrix symmetry Q(u, v) == Q(v, u) across all 3,132 canonical star classes (0 asymmetries).
    """
    total_edge_pairs = 0
    edge0_pairs = 0
    mismatches = 0
    edge0_mismatches = 0

    for stem in ["gamma3_aut864", "gamma4_aut3888"]:
        adj, gens = znc.load_graph(str(REPO_ROOT / "data" / "controls"), stem)
        invs, _ = znc.involutions(adj, gens)
        for a, t, _ in invs:
            q = znc.quotient(adj, a, t)
            mu, nu = znc.star_maps(q)
            X, rep, flip, NE, Q_mat = q["X"], q["rep"], q["flip"], q["NE"], q["Q"]

            # 1. Edge 0 direct star_to_quotient_matrix verification
            edge0_orbits = [o for o in range(len(rep)) if NE[rep[o]][0] == 0]
            n0 = len(edge0_orbits)
            mu0_local = tuple(mu[0][x + 2] - 2 for x in range(n0))
            nu0_local = tuple(nu[0][x + 2] - 2 for x in range(n0))
            Q_star = star_to_quotient_matrix({"mu_canon": mu0_local, "nu_canon": nu0_local})

            for i in range(n0):
                for j in range(i + 1, n0):
                    edge0_pairs += 1
                    o, w = edge0_orbits[i], edge0_orbits[j]
                    if Q_star[(i, j)] != Q_mat[o][w]:
                        edge0_mismatches += 1

            # 2. Comprehensive check across all edge orbits
            for p in range(q["d"]["m"]):
                edge_orbits = [o for o in range(len(rep)) if NE[rep[o]][0] == 2 * p]
                for i, o in enumerate(edge_orbits):
                    for j, w in enumerate(edge_orbits):
                        if i < j:
                            total_edge_pairs += 1
                            u_pt = NE[rep[o]][1]
                            v_pt = NE[rep[w]][1]
                            x_rep = X[rep[o]][rep[w]]
                            x_flip = X[rep[o]][flip[rep[w]]]

                            expected_rep = int(v_pt == mu[2 * p][u_pt])
                            expected_flip = int(v_pt == nu[2 * p][u_pt])
                            if x_rep != expected_rep or x_flip != expected_flip:
                                mismatches += 1
                            if Q_mat[o][w] != x_rep + x_flip:
                                mismatches += 1
                            if Q_mat[o][w] != Q_mat[w][o]:
                                mismatches += 1

    assert total_edge_pairs == 77220
    assert mismatches == 0
    assert edge0_pairs == 20520
    assert edge0_mismatches == 0

    # 3. Exhaustive symmetry verification across all 3,132 canonical star classes
    total_asymmetries = 0
    for sc in all_classes:
        Q = star_to_quotient_matrix(sc)
        mu, nu = sc.mu_canon, sc.nu_canon
        for u in range(12):
            for v in range(u + 1, 12):
                val_uv = Q[(u, v)]
                val_vu = (1 if u == mu[v] else 0) + (1 if u == nu[v] else 0)
                if val_uv != val_vu:
                    total_asymmetries += 1

    assert total_asymmetries == 0


def test_subcube_variable_indexing():
    """Verify pair_idx, p_var, b_var formulas and 21 K=empty units."""
    # Test pair_idx boundaries
    assert pair_idx(0, 1) == 0
    assert pair_idx(1, 0) == 0
    assert pair_idx(0, 41) == 40
    assert pair_idx(40, 41) == 860

    with pytest.raises(ValueError):
        pair_idx(5, 5)

    # Test p_var and b_var
    assert p_var(0, 1) == 1
    assert b_var(0, 1) == 2
    assert p_var(40, 41) == 1721
    assert b_var(40, 41) == 1722

    # Test 21 K=empty units
    k_units = k_empty_units()
    assert len(k_units) == 21
    assert k_units[0] == -1
    assert k_units[1] == -163
    assert k_units[20] == -1721
    assert all(lit < 0 for lit in k_units)


def test_dimacs_subcube_compliance(all_classes):
    """Verify that star_to_unit_clauses and export_subcube produce valid DIMACS files."""
    base_cnf = ensure_base_cnf()
    assert base_cnf.is_file()

    # Sample 5 star classes
    sample = [all_classes[i] for i in [0, 500, 1000, 2000, 3131]]

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_path = Path(tmpdir)

        for sc in sample:
            # 1. Check unit clauses
            units = star_to_unit_clauses(sc, deduplicate_mate_p=True)
            assert len(units) == 126
            lits = [c[0] for c in units]

            # All variables in range [1, 1722]
            assert all(1 <= abs(l) <= 1722 for l in lits)

            # No contradictory units (+x and -x simultaneously)
            assert len(set(lits)) == len(lits)
            assert len(set(abs(l) for l in lits)) == len(lits)

            # 2. Check full subcube export
            out_file = tmp_path / f"test_star_{sc.class_id}.cnf"
            n_clauses = export_subcube(base_cnf, sc, out_file, deduplicate_mate_p=True)

            # Verify file content
            with open(out_file, "r", encoding="ascii") as f:
                lines = f.readlines()

            # First non-comment line must be p cnf 758982 <n_clauses>
            header_line = next(line for line in lines if line.startswith("p cnf "))
            parts = header_line.split()
            assert parts[1] == "cnf"
            assert parts[2] == "758982"
            assert int(parts[3]) == n_clauses
            assert n_clauses == 2955834 + 21 + 126

            # Every clause line must end with 0
            for line in lines:
                s = line.strip()
                if not s or s.startswith("c") or s.startswith("p"):
                    continue
                assert s.endswith(" 0")


def test_benchmark_harness_execution(all_classes):
    """Verify CaDiCaL local execution, stdout parsing, and BenchmarkResult creation."""
    assert LOCAL_CADICAL.is_file()

    base_cnf = ensure_base_cnf()
    sc = all_classes[0]

    with tempfile.TemporaryDirectory() as tmpdir:
        cnf_path = Path(tmpdir) / "bench_test.cnf"
        drat_path = Path(tmpdir) / "bench_test.drat"

        n_clauses = export_subcube(base_cnf, sc, cnf_path)

        # Run with short timeout (3 seconds)
        res = run_cadical(
            cnf_path=cnf_path,
            drat_path=drat_path,
            timeout=3.0,
            class_id=sc.class_id,
            partition_str=str(sc.partition),
            cnf_clauses=n_clauses,
        )

        assert isinstance(res, BenchmarkResult)
        assert res.class_id == 0
        assert res.status in ("UNKNOWN", "UNSATISFIABLE", "SATISFIABLE")
        assert res.conflicts >= 0
        assert res.decisions >= 0
        assert res.propagations >= 0
        assert res.wall_time_s >= 0.0
        assert res.cnf_clauses == n_clauses
