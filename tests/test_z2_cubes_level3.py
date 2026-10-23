"""Property tests for the level-3 hZ2 cube trees.

The numbers 36714 and 22432 are the kernel values of `pv(y2, y3)` in
Conway/TestZ2CubesLevel3.lean.  A cube literal is a signed `Cnf.andvar`
index.  `ConwayCNF.units` turns each literal into a one-literal clause.
"""

from __future__ import annotations

import random
from typing import Dict, List, Sequence

import pytest

from scripts.export_z2_cubes12 import (
    BASE_VARS,
    FLIP,
    REMAINING_SUBCASE_TUPLES,
    compute_subcase_info,
    pv,
)
from scripts.export_z2_cubes_level3 import (
    CUBES_PER_SUBCASE,
    OUTER_ALLNEG_CUBE_ID,
    SEMI_NEGATIVE_CUBE_IDS,
    TOTAL_CUBES,
    chain_cubes,
    compute_level3_info,
    export_level3,
    iter_level3_cubes,
    iter_level4_allneg_probe,
    level3_cube_is_closed,
    level4_allneg_child,
    main,
    same_orbit,
    units_cnf_text,
)
from scripts.triage_z2_level3_pilot import first_cubes

# Kernel anchors from Conway/TestZ2CubesLevel3.lean.
LEAN_PV_C1_S3 = 36714
LEAN_PV_C0_S72 = 22432


def y2_vars(info: dict) -> List[int]:
    return [pv(info["y2"], k) for k in info["candidates"]]


def conflicts(left: Sequence[int], right: Sequence[int]) -> bool:
    right_set = set(right)
    return any(-lit in right_set for lit in left)


def satisfied(cube: Sequence[int], val: Dict[int, bool]) -> bool:
    for lit in cube:
        bit = val[abs(lit)]
        if (lit > 0 and not bit) or (lit < 0 and bit):
            return False
    return True


def satisfied_indices(cubes: Sequence[Sequence[int]], val: Dict[int, bool]) -> List[int]:
    return [i for i, cube in enumerate(cubes) if satisfied(cube, val)]


def full_assignment(cubes: Sequence[Sequence[int]], true_vars: Sequence[int]) -> Dict[int, bool]:
    variables = {abs(lit) for cube in cubes for lit in cube}
    true_set = set(true_vars)
    return {var: var in true_set for var in variables}


def test_level3_counts_match_lean_trees():
    assert len(REMAINING_SUBCASE_TUPLES) == 12
    total = 0
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_level3_info(c)
        assert len(info["cubes"]) == CUBES_PER_SUBCASE
        total += len(info["cubes"])
    assert total == TOTAL_CUBES == 15576


def test_lean_anchor_variables_and_polarity():
    c1 = compute_level3_info((2, 1, 3))
    assert c1["name"] == "Z2_c1_s3"
    assert c1["y2"] == 4
    assert c1["y3"] == 5
    assert pv(c1["y2"], c1["y3"]) == LEAN_PV_C1_S3
    assert c1["cubes"][0] == [LEAN_PV_C1_S3]
    assert c1["cubes"][-1][0] == -LEAN_PV_C1_S3

    c0 = compute_level3_info((44, 1, 72))
    assert c0["name"] == "Z2_c0_s72"
    assert c0["y2"] == 2
    assert c0["y3"] == 3
    assert pv(c0["y2"], c0["y3"]) == LEAN_PV_C0_S72
    assert c0["cubes"][0] == [LEAN_PV_C0_S72]


def test_andvar_formula_range():
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_level3_info(c)
        for cube in info["cubes"]:
            for lit in cube:
                var = abs(lit)
                assert 7057 <= var < BASE_VARS
                off = var - 7057
                y, rem = divmod(off, 7056)
                flip_y, k = divmod(rem, 84)
                assert flip_y == FLIP[y]
                assert pv(y, k) == var
                assert y in (info["y2"], info["y3"])


def test_last_cube_is_level2_all_negative_leaf():
    for c in REMAINING_SUBCASE_TUPLES:
        level2 = compute_subcase_info(c)
        level3 = compute_level3_info(c)
        assert level3["y2"] == level2["y2"]
        assert level3["candidates"] == level2["candidates"]
        assert level3["cubes"][-1] == level2["cubes"][37]
        assert level3["cubes"][-1] == [-pv(level3["y2"], k) for k in level3["candidates"]]


def test_positive_leaves_are_mutually_exclusive():
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_level3_info(c)
        cubes = info["cubes"]
        variables = y2_vars(info)
        var_set = set(variables)
        index = {var: i for i, var in enumerate(variables)}
        positive = cubes[:-1]
        groups: Dict[int, List[List[int]]] = {}
        for cube in positive:
            assert any(lit > 0 for lit in cube)
            pos = [lit for lit in cube if lit in var_set]
            assert pos == [pos[0]]
            groups.setdefault(pos[0], []).append(cube)
            i = index[pos[0]]
            for earlier in variables[:i]:
                assert -earlier in cube
        assert set(groups) == set(variables)
        # The y3 branch is the single positive literal.  Every other partner
        # of y2 is refined by a chain, whose leaves conflict on y3 literals.
        y3_var = pv(info["y2"], info["y3"])
        assert same_orbit(info["y3"], info["candidates"][0])
        assert groups[y3_var] == [[y3_var]]
        for var, group in groups.items():
            if var == y3_var:
                continue
            for i, left in enumerate(group):
                left_y3 = [lit for lit in left if abs(lit) not in var_set]
                for right in group[i + 1 :]:
                    right_y3 = [lit for lit in right if abs(lit) not in var_set]
                    assert conflicts(left_y3, right_y3)
        last = set(cubes[-1])
        for cube in positive:
            assert any(-lit in last for lit in cube if lit > 0)


def test_every_assignment_hits_one_cube():
    for c in REMAINING_SUBCASE_TUPLES:
        info = compute_level3_info(c)
        cubes = info["cubes"]
        variables = y2_vars(info)
        inner_vars = sorted(
            {abs(lit) for cube in cubes for lit in cube if abs(lit) not in set(variables)}
        )

        def check(true_vars: Sequence[int]) -> None:
            val = full_assignment(cubes, true_vars)
            hits = satisfied_indices(cubes, val)
            assert len(hits) == 1

        check([])
        check(variables)
        check(inner_vars)
        for i, var in enumerate(variables):
            check([var])
            check(variables[i:])
            if inner_vars:
                check([var, inner_vars[0]])
                check([var, *inner_vars])

        rng = random.Random(1000 + c[0] + c[2])
        pool = variables + inner_vars
        for _ in range(30):
            chosen = [var for var in pool if rng.getrandbits(1)]
            check(chosen)


def test_chain_helper_matches_one_level_partition():
    ks = [2, 5, 9]
    cubes = chain_cubes(lambda k: 100 + k, lambda _k: [[]], ks)
    assert cubes == [[102], [-102, 105], [-102, -105, 109], [-102, -105, -109]]
    val = {102: False, 105: True, 109: True}
    hits = satisfied_indices(cubes, val)
    assert hits == [1]


def test_units_text_preserves_sign():
    text = units_cnf_text([LEAN_PV_C1_S3, -LEAN_PV_C0_S72])
    assert text == f"p cnf {LEAN_PV_C1_S3} 2\n{LEAN_PV_C1_S3} 0\n-{LEAN_PV_C0_S72} 0\n"


def test_chunked_export_manifest_and_unit_files(tmp_path):
    result = export_level3(
        tmp_path,
        subcases=[(2, 1, 3)],
        chunk_size=2,
        chunk_index=0,
        formats=("cubes", "icnf", "cnf"),
    )
    assert result["exported_cubes"] == 2
    manifest = (tmp_path / "cubes_level3_manifest.json").read_text(encoding="utf-8")
    import json

    payload = json.loads(manifest)
    assert payload["partial"] is True
    assert payload["refutation_status"] == "PENDING"
    assert payload["entries"][0]["case_id"] == "Z2_c1_s3"
    assert payload["entries"][0]["cube_id"] == 0
    assert payload["entries"][0]["unit_literals"] == [LEAN_PV_C1_S3]
    assert payload["cubes"]["Z2_c1_s3"]["0"] == [LEAN_PV_C1_S3]
    assert payload["cubes"]["Z2_c1_s3"]["1"] == payload["entries"][1]["unit_literals"]

    cnf = (tmp_path / "cnf" / "Z2_c1_s3" / "Z2_c1_s3_cube_0000.cnf").read_text(encoding="ascii")
    assert cnf == f"p cnf {LEAN_PV_C1_S3} 1\n{LEAN_PV_C1_S3} 0\n"
    icnf = (tmp_path / "icnf" / "Z2_c1_s3.icnf").read_text(encoding="ascii")
    assert icnf.splitlines()[0] == f"a {LEAN_PV_C1_S3} 0"
    cubes = (tmp_path / "cubes" / "Z2_c1_s3.cubes").read_text(encoding="ascii")
    assert cubes.splitlines()[0] == str(LEAN_PV_C1_S3)
    assert not (tmp_path / "cnf" / "Z2_c1_s3" / "Z2_c1_s3_cube_0002.cnf").exists()


def test_standalone_export_requires_a_chunk():
    with pytest.raises(SystemExit):
        main(["--format", "standalone"])


def test_level4_allneg_skips_closed_cubes_and_extends_open_ones():
    assert len(SEMI_NEGATIVE_CUBE_IDS) == 36
    assert OUTER_ALLNEG_CUBE_ID == 1297
    assert 0 not in SEMI_NEGATIVE_CUBE_IDS
    assert 1 not in SEMI_NEGATIVE_CUBE_IDS
    probe = iter_level4_allneg_probe()
    assert len(probe) == 24
    assert {(row["case_id"], row["parent_cube_id"]) for row in probe} == {
        (subcase_name, cube_id)
        for subcase_name in (
            "Z2_c1_s3", "Z2_c1_s4", "Z2_c1_s24", "Z2_c1_s25", "Z2_c1_s26",
            "Z2_c1_s44", "Z2_c1_s60", "Z2_c0_s2", "Z2_c0_s6", "Z2_c0_s45",
            "Z2_c0_s46", "Z2_c0_s72",
        )
        for cube_id in (0, 1)
    }
    for subcase in REMAINING_SUBCASE_TUPLES:
        info = compute_level3_info(subcase)
        for closed in list(SEMI_NEGATIVE_CUBE_IDS) + [OUTER_ALLNEG_CUBE_ID]:
            assert level3_cube_is_closed(closed)
            with pytest.raises(ValueError):
                level4_allneg_child(info, closed)
        for cube_id in (0, 1):
            child = level4_allneg_child(info, cube_id)
            parent = info["cubes"][cube_id]
            assert child["unit_literals"][: len(parent)] == parent
            extra = child["unit_literals"][len(parent) :]
            assert extra
            assert all(lit < 0 for lit in extra)
            y4 = child["y4"]
            assert y4 < FLIP[y4]
            assert {abs(lit) for lit in extra} == {pv(y4, k) for k in child["partner_candidates"]}
            used_orbits = set()
            for vertex in info["U"] + [info["y2"], child["partner_of_y2"]]:
                used_orbits.add(vertex)
                used_orbits.add(FLIP[vertex])
            if child["partner_of_y3"] is not None:
                used_orbits.add(info["y3"])
                used_orbits.add(FLIP[info["y3"]])
                used_orbits.add(child["partner_of_y3"])
                used_orbits.add(FLIP[child["partner_of_y3"]])
            assert y4 not in used_orbits
            assert FLIP[y4] not in used_orbits


def test_pilot_sample_is_the_first_fifty_cubes():
    rows = first_cubes(50)
    assert len(rows) == 50
    assert rows[0]["case_id"] == "Z2_c1_s3"
    assert rows[0]["cube_id"] == 0
    assert rows[0]["unit_literals"] == [LEAN_PV_C1_S3]
    assert rows[-1]["cube_id"] == 49
    assert [row["global_id"] for row in rows] == list(range(50))
    streamed = list(iter_level3_cubes([(2, 1, 3)]))
    assert streamed[49]["unit_literals"] == rows[-1]["unit_literals"]
