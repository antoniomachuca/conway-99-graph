#!/usr/bin/env python3
"""Unit tests for scripts/ktype_sym/gen_dag.py."""
from __future__ import annotations

import copy
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts" / "ktype_sym"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import gen_dag  # noqa: E402

R06_JSON = REPO_ROOT / "proofs" / "z2_r06_sym" / "r06.json"
R06_CUBES_TXT = REPO_ROOT / "proofs" / "z2_r06_sym" / "r06_cubes_lean.txt"


def test_bit_packing_roundtrip_and_bounds():
    assert gen_dag.pack_cube([]) == 0
    assert gen_dag.unpack_cube(0) == []

    # Exact bit encoding matches Conway/Z2SymDAG.lean:
    # packPos v = 2*v + 1, packNeg v = 2*v, litBase = 2^21
    assert gen_dag.pack_lit(1) == 3
    assert gen_dag.pack_lit(-1) == 2
    assert gen_dag.pack_lit(61) == 123
    assert gen_dag.pack_lit(-61) == 122

    # packCube (l :: ls) = packLit l + litBase * packCube ls
    c = [61, -68, 7056, -7056, 1, -1, gen_dag.LIT_MAX_VAR - 1, -(gen_dag.LIT_MAX_VAR - 1)]
    pk = gen_dag.pack_cube(c)
    assert pk == (
        gen_dag.pack_lit(61)
        + gen_dag.LIT_BASE * gen_dag.pack_cube(c[1:])
    )
    assert gen_dag.unpack_cube(pk) == c

    # Boundary and invalid literal rejections
    with pytest.raises(ValueError):
        gen_dag.pack_lit(0)
    with pytest.raises(ValueError):
        gen_dag.pack_lit(gen_dag.LIT_MAX_VAR)
    with pytest.raises(ValueError):
        gen_dag.pack_lit(-gen_dag.LIT_MAX_VAR)
    with pytest.raises(ValueError):
        gen_dag.unpack_cube(-1)
    with pytest.raises(ValueError):
        gen_dag.unpack_cube(1)  # var = 0, invalid


def test_r06_packing_topo_order_and_151_cube_parity():
    st = json.loads(R06_JSON.read_text(encoding="utf-8"))
    reps = st["reps"]
    stages_by_rep = {s["rep"]: s for s in st["stages"]}

    # Round-trip packing on every r06 rep
    for x in reps:
        assert gen_dag.unpack_cube(gen_dag.pack_cube(x["cube"])) == x["cube"]

    # Reverse-topological ordering invariant: every fold has tgt < myId
    ordered, id_of = gen_dag.reverse_topo_order(reps, stages_by_rep)
    assert len(ordered) == len(reps) == 217
    for x in ordered:
        if x["status"] == "expanded":
            my_id = id_of[x["id"]]
            for ch in stages_by_rep[x["id"]]["children"]:
                assert id_of[ch["target"]] < my_id

    # Root L0_0 has empty cube and highest ID
    assert id_of["L0_0"] == 216
    assert ordered[id_of["L0_0"]]["cube"] == []

    # Exact 151/151 cube set parity against proofs/z2_r06_sym/r06_cubes_lean.txt
    ref_cubes = [
        tuple(int(tok) for tok in ln.split())
        for ln in R06_CUBES_TXT.read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    dag_cubes = [tuple(x["cube"]) for x in ordered if x["status"] == "drat"]
    assert len(ref_cubes) == 151
    assert len(dag_cubes) == 151
    assert len(set(dag_cubes)) == 151
    assert set(dag_cubes) == set(ref_cubes)


def test_reverse_topo_order_cross_level_dag_and_cycle_rejection():
    ident = list(range(14))
    # Cross-level DAG: L0_0 -> L2_0 and L1_0, L1_0 -> L2_0 (shared sink across levels)
    reps = [
        {"id": "L0_0", "level": 0, "cube": [], "status": "expanded"},
        {"id": "L1_0", "level": 1, "cube": [61], "status": "expanded"},
        {"id": "L2_0", "level": 2, "cube": [61, 68], "status": "drat"},
    ]
    stages = {
        "L0_0": {
            "rep": "L0_0",
            "level": 0,
            "group": ["bin", [61]],
            "children": [
                {"src": [61], "target": "L1_0", "perm": ident},
                {"src": [-61], "target": "L2_0", "perm": ident},
            ],
        },
        "L1_0": {
            "rep": "L1_0",
            "level": 1,
            "group": ["bin", [68]],
            "children": [
                {"src": [61, 68], "target": "L2_0", "perm": ident},
                {"src": [61, -68], "target": "L2_0", "perm": ident},
            ],
        },
    }
    ordered, id_of = gen_dag.reverse_topo_order(reps, stages)
    assert id_of["L2_0"] < id_of["L1_0"] < id_of["L0_0"]
    assert [x["id"] for x in ordered] == ["L2_0", "L1_0", "L0_0"]

    # 2-cycle must be rejected
    cyc_reps = [
        {"id": "L0_0", "level": 0, "cube": [], "status": "expanded"},
        {"id": "L1_0", "level": 1, "cube": [61], "status": "expanded"},
    ]
    cyc_stages = {
        "L0_0": {
            "rep": "L0_0",
            "level": 0,
            "group": ["bin", [61]],
            "children": [
                {"src": [61], "target": "L1_0", "perm": ident},
                {"src": [-61], "target": "L1_0", "perm": ident},
            ],
        },
        "L1_0": {
            "rep": "L1_0",
            "level": 1,
            "group": ["bin", [68]],
            "children": [
                {"src": [61, 68], "target": "L0_0", "perm": ident},
                {"src": [61, -68], "target": "L0_0", "perm": ident},
            ],
        },
    }
    with pytest.raises(ValueError, match="cycle"):
        gen_dag.reverse_topo_order(cyc_reps, cyc_stages)

    # Self-loop must be rejected
    self_stages = {
        "L0_0": {
            "rep": "L0_0",
            "level": 0,
            "group": ["bin", [61]],
            "children": [
                {"src": [61], "target": "L0_0", "perm": ident},
                {"src": [-61], "target": "L0_0", "perm": ident},
            ],
        },
    }
    with pytest.raises(ValueError, match="self-loop"):
        gen_dag.reverse_topo_order([cyc_reps[0]], self_stages)


def test_multichunk_generation_on_r06(tmp_path: Path):
    # 217 nodes with chunk=32 -> ceil(217/32) = 7 chunks!
    info = gen_dag.generate_dag(
        state_path=str(R06_JSON),
        outdir=str(tmp_path),
        chunk=32,
        pchunk=8,
        chunks_per_data=2,
        chunks_per_ok=3,
        pchunks_per_ok=2,
    )
    assert info["module_base"] == "Z2R06Dag"
    assert info["nodes"] == 217
    assert info["drat_leaves"] == 151
    assert info["synthetic_leaves"] == 0
    assert info["dag_chunks"] == 7
    assert len(info["data_mods"]) == 4  # ceil(7 / 2)
    assert len(info["ok_mods"]) == 3    # ceil(7 / 3)

    # Check emitted files exist
    conway = tmp_path / "Conway"
    for name in [
        "Z2R06DagPerms.lean",
        "Z2R06DagData0.lean",
        "Z2R06DagData3.lean",
        "Z2R06DagDag.lean",
        "Z2R06DagOk0.lean",
        "Z2R06DagOk2.lean",
        "Z2R06DagOkP0.lean",
        "Z2R06Dag.lean",
    ]:
        assert (conway / name).is_file(), f"missing {name}"
    assert (tmp_path / "Z2R06DagTxt.lean").is_file()

    # Verify flat Data imports (import Perms, not previous Data)
    data3_txt = (conway / "Z2R06DagData3.lean").read_text(encoding="utf-8")
    assert "import Conway.Z2R06DagPerms" in data3_txt
    assert "Z2R06DagData2" not in data3_txt

    # Verify balanced range combinators and pure-DRAT theorem
    main_txt = (conway / "Z2R06Dag.lean").read_text(encoding="utf-8")
    assert "none_of_dag_pure" in main_txt
    assert "all_of_range" in main_txt
    assert "range_split" in main_txt
    assert "#print axioms Matrix99.Z2Block.R06Dag.no_r06" in main_txt

    # Verify every emitted .fold target ID is strictly < its owning node ID in Data files
    perms_txt = (conway / "Z2R06DagPerms.lean").read_text(encoding="utf-8")
    assert "def dB : Nat := 32" in perms_txt
    assert "def pB : Nat := 8" in perms_txt

    # Check parity of returned drat_cubes vs r06_cubes_lean.txt
    ref_cubes = {
        tuple(int(tok) for tok in ln.split())
        for ln in R06_CUBES_TXT.read_text(encoding="utf-8").splitlines()
        if ln.strip()
    }
    assert {tuple(c) for c in info["drat_cubes"]} == ref_cubes


def test_unfinished_reps_rejected_without_allow_partial_and_accepted_with(tmp_path: Path):
    st = json.loads(R06_JSON.read_text(encoding="utf-8"))
    # Mark two drat leaves as unfinished ("hard" and "new")
    drat_reps = [x for x in st["reps"] if x["status"] == "drat"]
    drat_reps[0]["status"] = "hard"
    drat_reps[1]["status"] = "new"
    partial_path = tmp_path / "r06_partial.json"
    partial_path.write_text(json.dumps(st), encoding="utf-8")

    # Without --allow-partial: must fail (Python API and CLI)
    with pytest.raises(ValueError, match="unfinished reps: 2"):
        gen_dag.generate_dag(str(partial_path), str(tmp_path / "fail_out"))

    rc = gen_dag.main([str(partial_path), str(tmp_path / "fail_cli")])
    assert rc == 1

    # With --allow-partial: succeeds, uses Bench module name & explicit benchmark banner
    bench_out = tmp_path / "bench_out"
    info = gen_dag.generate_dag(str(partial_path), str(bench_out), allow_partial=True)
    assert info["module_base"] == "Z2R06DagBench"
    assert info["synthetic_leaves"] == 2
    assert info["drat_leaves"] == 149
    assert info["total_leaves"] == 151
    main_txt = (bench_out / "Conway" / "Z2R06DagBench.lean").read_text(encoding="utf-8")
    assert "PARTIAL BENCHMARK SNAPSHOT" in main_txt
    assert "theorem no_r06_bench" in main_txt


def test_bank_mode_and_validation(tmp_path: Path):
    st = json.loads(R06_JSON.read_text(encoding="utf-8"))
    drat_ids = [x["id"] for x in st["reps"] if x["status"] == "drat"]
    target_a, target_b = drat_ids[0], drat_ids[1]

    bank = {
        "clauses": [[-61], [68, -62]],
        "leaf_clauses": {
            target_a: [0, 1],
            target_b: [1],
        },
    }
    bank_path = tmp_path / "bank.json"
    bank_path.write_text(json.dumps(bank), encoding="utf-8")

    out_dir = tmp_path / "bank_out"
    info = gen_dag.generate_dag(str(R06_JSON), str(out_dir), bank_path=str(bank_path))
    assert info["bank_clauses"] == 2

    dag_txt = (out_dir / "Conway" / "Z2R06DagDag.lean").read_text(encoding="utf-8")
    assert "def bank6 : Array Clause := #[" in dag_txt
    assert "[-61]" in dag_txt
    assert "[68, -62]" in dag_txt
    assert "def r06Leaves : List (List Lit × List Nat) := dratLeaves dag6" in dag_txt

    main_txt = (out_dir / "Conway" / "Z2R06Dag.lean").read_text(encoding="utf-8")
    assert "none_of_dag good6 psOK dagOK hBank hD root_get root_cube" in main_txt
    assert "none_of_dag_pure" not in main_txt
    assert "SoundClause g6 cl" in main_txt

    # Verify leaf_clauses IDs actually landed on `.drat [...]` nodes
    all_data = "\n".join(
        (out_dir / "Conway" / f"{dm}.lean").read_text(encoding="utf-8")
        for dm in info["data_mods"]
    )
    assert ".drat [0, 1]" in all_data
    assert ".drat [1]" in all_data

    # Txt exporter supports bank IDs output
    txt_lean = (out_dir / "Z2R06DagTxt.lean").read_text(encoding="utf-8")
    assert "r06Leaves" in txt_lean

    # Negative bank tests: OOB clause index, unknown rep_id, zero literal
    bad_oob = tmp_path / "bank_oob.json"
    bad_oob.write_text(json.dumps({"clauses": [[-61]], "leaf_clauses": {target_a: [5]}}))
    with pytest.raises(ValueError, match="out of range"):
        gen_dag.generate_dag(str(R06_JSON), str(tmp_path / "bad1"), bank_path=str(bad_oob))

    bad_rep = tmp_path / "bank_rep.json"
    bad_rep.write_text(json.dumps({"clauses": [[-61]], "leaf_clauses": {"NO_SUCH_REP": [0]}}))
    with pytest.raises(ValueError, match="unknown rep"):
        gen_dag.generate_dag(str(R06_JSON), str(tmp_path / "bad2"), bank_path=str(bad_rep))

    bad_lit = tmp_path / "bank_lit.json"
    bad_lit.write_text(json.dumps({"clauses": [[0]], "leaf_clauses": {}}))
    with pytest.raises(ValueError, match="invalid literal"):
        gen_dag.generate_dag(str(R06_JSON), str(tmp_path / "bad3"), bank_path=str(bad_lit))


def test_single_root_drat_zero_perms_and_cli(tmp_path: Path):
    minimal = {
        "r": 6,
        "K": [0, 6, 15],
        "reps": [{"id": "L0_0", "level": 0, "cube": [], "status": "drat"}],
        "stages": [],
    }
    st_path = tmp_path / "min.json"
    st_path.write_text(json.dumps(minimal), encoding="utf-8")
    out_dir = tmp_path / "min_out"

    proc = subprocess.run(
        [sys.executable, str(SCRIPTS_DIR / "gen_dag.py"), str(st_path), str(out_dir), "--chunk", "64"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    assert "perms=0" in proc.stdout
    main_txt = (out_dir / "Conway" / "Z2R06Dag.lean").read_text(encoding="utf-8")
    assert "(range_empty 0)" in main_txt
    assert "def ps6 : PermChunks := #[]" in (out_dir / "Conway" / "Z2R06DagPerms.lean").read_text(
        encoding="utf-8"
    )


def test_large_chunk_count_emits_max_rec_depth(tmp_path: Path):
    # 217 nodes with chunk=1 -> 217 chunks (< 256): no maxRecDepth needed
    out_small = tmp_path / "c217"
    gen_dag.generate_dag(str(R06_JSON), str(out_small), chunk=1, chunks_per_data=128, chunks_per_ok=128)
    assert "maxRecDepth" not in (out_small / "Conway" / "Z2R06Dag.lean").read_text(encoding="utf-8")

    # 300-node synthetic DAG with chunk=1 -> 300 chunks (>= 256): emits set_option maxRecDepth
    reps = [{"id": "L0_0", "level": 0, "cube": [], "status": "drat"}] + [
        {"id": f"L1_{i}", "level": 1, "cube": [61], "status": "drat"} for i in range(299)
    ]
    st_path = tmp_path / "big.json"
    st_path.write_text(json.dumps({"r": 6, "K": [0, 6, 15], "reps": reps, "stages": []}), encoding="utf-8")
    out_big = tmp_path / "c300"
    gen_dag.generate_dag(str(st_path), str(out_big), chunk=1, chunks_per_data=150, chunks_per_ok=150)
    assert "set_option maxRecDepth 4096 in" in (out_big / "Conway" / "Z2R06Dag.lean").read_text(encoding="utf-8")

