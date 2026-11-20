"""
scripts/z2_kempty_stars

Symmetry-breaking star-orbit decomposition for K = empty (Cube 0)
under the edge-0 stabilizer in 2^7 \rtimes S_7 for Conway's 99-graph problem.
"""

from scripts.z2_kempty_stars.star_classes import (
    StarClass,
    StarClassEnumerator,
    enumerate_canonical_star_classes,
    generate_matchings,
    matching_to_perm,
    perm_to_matching,
    find_twin_edges,
    get_g0_generators,
    build_group_g0,
    act,
    cycle_partition,
    verify_orbit_sum,
)

from scripts.z2_kempty_stars.export_kempty_cubes import (
    pair_idx,
    p_var,
    b_var,
    k_empty_units,
    star_to_quotient_matrix,
    star_to_unit_clauses,
    export_subcube,
    ensure_base_cnf,
)

from scripts.z2_kempty_stars.benchmark_sample import (
    BenchmarkResult,
    run_cadical,
    sample_diverse_classes,
    benchmark_sample_classes,
)

__all__ = [
    "StarClass",
    "StarClassEnumerator",
    "enumerate_canonical_star_classes",
    "generate_matchings",
    "matching_to_perm",
    "perm_to_matching",
    "find_twin_edges",
    "get_g0_generators",
    "build_group_g0",
    "act",
    "cycle_partition",
    "verify_orbit_sum",
    "pair_idx",
    "p_var",
    "b_var",
    "k_empty_units",
    "star_to_quotient_matrix",
    "star_to_unit_clauses",
    "export_subcube",
    "ensure_base_cnf",
    "BenchmarkResult",
    "run_cadical",
    "sample_diverse_classes",
    "benchmark_sample_classes",
]
