#!/usr/bin/env python3
"""Generate modular Lean 4 chunked-Array DAG certificates targeting Conway/Z2SymDAG.lean.

Usage:
  gen_dag.py <state.json> <outdir>
             [--chunk 64] [--pchunk 64]
             [--chunks-per-data 32] [--chunks-per-ok 16] [--pchunks-per-ok 16]
             [--allow-partial] [--bank <bank.json>] [--name <ModuleBase>]

Emits under <outdir>:
  Conway/<M>Perms.lean          -- K-vector, CNF, chunk sizes, permutation chunks
  Conway/<M>Data<i>.lean        -- DAG node chunks (bit-packed Nat cubes, litBase = 2^21)
  Conway/<M>Dag.lean            -- Assembled DAGChunks, rootId/rootNode, optional clause bank, dratCubes
  Conway/<M>Ok<j>.lean          -- Kernel `decide +kernel` checks per DAG chunk + balanced RangeOK
  Conway/<M>OkP<j>.lean         -- Kernel `decide +kernel` checks per perm chunk + balanced RangeOK
  Conway/<M>.lean               -- Main theorem (`none_of_dag_pure` or `none_of_dag`) + `#print axioms`
  <M>Txt.lean                   -- Lean runner exporting DRAT leaf cubes (and bank IDs if --bank)

Reverse-topological ordering:
  Every fold edge `myId -> tgt` is strictly ordered so `tgt < myId` (leaves/deepest nodes get
  smaller IDs, root gets a larger ID), verified both in Python (Kahn's topological sort) and
  in the Lean kernel (`foldAt` checks `tgt < myId`).

Partial / benchmark mode (`--allow-partial`):
  Treats reps whose status is not in `{"drat", "expanded"}` as synthetic `.drat []` leaves and
  defaults the module name to `Z2R<r>DagBench` with an explicit benchmark banner.  Such files are
  for kernel/scale benchmarking only and do NOT represent a completed certificate unless every
  emitted leaf cube (including synthetic ones) is independently refuted with verified DRAT.
"""
from __future__ import annotations

import argparse
import heapq
import json
import os
import sys
from typing import Any

LIT_BASE = 2097152     # 2^21, matches Conway/Z2SymDAG.lean `litBase`
LIT_MAX_VAR = 1048576  # 2^20, matches Conway/Z2SymDAG.lean `litMaxVar`


def pack_lit(lit: int) -> int:
    """Pack a signed DIMACS literal (1 <= |lit| < 2^20) into a 21-bit code."""
    if not isinstance(lit, int) or isinstance(lit, bool):
        raise ValueError(f"literal must be int, got {type(lit).__name__}")
    if lit == 0 or abs(lit) >= LIT_MAX_VAR:
        raise ValueError(f"literal out of 21-bit range: {lit}")
    return (lit * 2 + 1) if lit > 0 else ((-lit) * 2)


def pack_cube(lits: list[int] | tuple[int, ...]) -> int:
    """Bit-pack a list of literals into a single Nat matching `SymDAG.packCube`."""
    n = 0
    for lit in reversed(lits):
        n = pack_lit(lit) + LIT_BASE * n
    return n


def unpack_cube(n: int) -> list[int]:
    """Unpack a Nat packed cube back to signed literals matching `SymDAG.unpackCube`."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 0:
        raise ValueError(f"packed cube must be non-negative int, got {n!r}")
    out: list[int] = []
    while n > 0:
        code = n % LIT_BASE
        var = code // 2
        if var == 0:
            raise ValueError(f"invalid zero variable code in packed cube: {code}")
        out.append(var if (code % 2 == 1) else -var)
        n //= LIT_BASE
    return out


def _rep_sort_key(rep: dict[str, Any]) -> tuple[int, int, str]:
    """Deterministic priority key: deepest levels first, then numeric sub-index, then id."""
    rid = rep["id"]
    sub = 0
    if "_" in rid:
        tail = rid.rsplit("_", 1)[1]
        if tail.isdigit():
            sub = int(tail)
    return (-int(rep["level"]), sub, rid)


def reverse_topo_order(
    reps: list[dict[str, Any]],
    stages_by_rep: dict[str, dict[str, Any]],
) -> tuple[list[dict[str, Any]], dict[str, int]]:
    """Assign reverse-topological IDs so every fold edge `u -> tgt` satisfies `id[tgt] < id[u]`.

    Uses Kahn's algorithm on the reversed dependency graph with priority `(-level, sub_idx, id)`,
    which reproduces standard deepest-level-first order on levelled trees while supporting
    arbitrary cross-level DAG folds and rejecting cycles.
    """
    rep_by_id: dict[str, dict[str, Any]] = {}
    for rep in reps:
        rid = rep["id"]
        if rid in rep_by_id:
            raise ValueError(f"duplicate rep id: {rid}")
        rep_by_id[rid] = rep

    # Out-dependencies: expanded rep u depends on every child target tgt (tgt must get smaller ID).
    out_deps: dict[str, set[str]] = {rid: set() for rid in rep_by_id}
    parents_of: dict[str, list[str]] = {rid: [] for rid in rep_by_id}

    for rid, stg in stages_by_rep.items():
        if rid not in rep_by_id:
            raise ValueError(f"stage references unknown rep id: {rid}")
        rep = rep_by_id[rid]
        if rep["status"] != "expanded":
            continue
        for ch in stg["children"]:
            tgt = ch["target"]
            if tgt not in rep_by_id:
                raise ValueError(f"stage for {rid} references unknown target: {tgt}")
            if tgt == rid:
                raise ValueError(f"self-loop detected on rep {rid}")
            if tgt not in out_deps[rid]:
                out_deps[rid].add(tgt)
                parents_of[tgt].append(rid)

    rem_deps = {rid: len(deps) for rid, deps in out_deps.items()}
    heap: list[tuple[int, int, str]] = []
    for rid, deg in rem_deps.items():
        if deg == 0:
            heapq.heappush(heap, _rep_sort_key(rep_by_id[rid]))

    ordered: list[dict[str, Any]] = []
    id_of: dict[str, int] = {}

    while heap:
        _, _, rid = heapq.heappop(heap)
        id_of[rid] = len(ordered)
        ordered.append(rep_by_id[rid])
        for parent in parents_of[rid]:
            rem_deps[parent] -= 1
            if rem_deps[parent] == 0:
                heapq.heappush(heap, _rep_sort_key(rep_by_id[parent]))

    if len(ordered) != len(reps):
        stuck = sorted(rid for rid, deg in rem_deps.items() if deg > 0)
        raise ValueError(
            f"cycle detected in DAG stages ({len(stuck)} nodes unreachable in reverse topo sort, "
            f"e.g. {stuck[:5]})"
        )

    # Double-check strict DAG invariant `tgt < myId` on every fold edge.
    for rep in ordered:
        if rep["status"] == "expanded":
            my_id = id_of[rep["id"]]
            for ch in stages_by_rep[rep["id"]]["children"]:
                tgt_id = id_of[ch["target"]]
                if not (tgt_id < my_id):
                    raise ValueError(
                        f"DAG ordering invariant violated: {rep['id']} ({my_id}) -> "
                        f"{ch['target']} ({tgt_id})"
                    )

    return ordered, id_of


def build_balanced_range(terms: list[str], empty_lo: int = 0) -> str:
    """Combine contiguous `RangeOK` proof terms via a balanced `range_split` binary tree."""
    if not terms:
        return f"(range_empty {empty_lo})"
    if len(terms) == 1:
        return terms[0]
    mid = len(terms) // 2
    left = build_balanced_range(terms[:mid], empty_lo)
    right = build_balanced_range(terms[mid:], empty_lo)
    return f"(range_split {left} {right})"


def load_bank(bank_path: str, rep_by_id: dict[str, dict[str, Any]]) -> tuple[list[list[int]], dict[str, list[int]]]:
    """Load and validate an optional blocking-clause bank JSON file.

    Schema:
      {
        "clauses": [[-10, 20], ...],             // list of Clause (or {"lits": [...]})
        "leaf_clauses": {"L5_0": [0, 1], ...}    // optional map rep_id -> list of clause indices
      }
    """
    with open(bank_path, "r", encoding="utf-8") as f:
        raw = json.load(f)
    if not isinstance(raw, dict) or "clauses" not in raw:
        raise ValueError("bank JSON must be an object with a 'clauses' list")

    clauses: list[list[int]] = []
    for i, item in enumerate(raw["clauses"]):
        lits = item["lits"] if isinstance(item, dict) else item
        if not isinstance(lits, list):
            raise ValueError(f"bank clause {i} must be a list of ints")
        parsed: list[int] = []
        for lit in lits:
            if not isinstance(lit, int) or isinstance(lit, bool) or lit == 0:
                raise ValueError(f"bank clause {i} has invalid literal: {lit!r}")
            parsed.append(lit)
        clauses.append(parsed)

    n_clauses = len(clauses)
    leaf_clauses: dict[str, list[int]] = {}
    for rid, ids in raw.get("leaf_clauses", {}).items():
        if rid not in rep_by_id:
            raise ValueError(f"bank leaf_clauses references unknown rep id: {rid}")
        if not isinstance(ids, list):
            raise ValueError(f"bank leaf_clauses[{rid!r}] must be a list of ints")
        for idx in ids:
            if not isinstance(idx, int) or isinstance(idx, bool) or idx < 0 or idx >= n_clauses:
                raise ValueError(
                    f"bank clause index {idx!r} for {rid} out of range [0, {n_clauses})"
                )
        leaf_clauses[rid] = list(ids)

    return clauses, leaf_clauses


def _fmt_int_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def _fmt_dtree(
    stg: dict[str, Any],
    pidx: dict[tuple[int, ...], int],
    id_of: dict[str, int],
) -> str:
    ch = stg["children"]
    gk, vs = stg["group"]
    if not isinstance(vs, list) or len(vs) == 0:
        raise ValueError(f"stage for {stg['rep']} has empty variable list")
    if len(ch) != len(vs) + 1:
        raise ValueError(
            f"stage for {stg['rep']} (group {gk}) expected {len(vs) + 1} children, got {len(ch)}"
        )
    for v in vs:
        if not isinstance(v, int) or isinstance(v, bool) or v <= 0 or v >= LIT_MAX_VAR:
            raise ValueError(f"stage for {stg['rep']} has out-of-range split var: {v}")

    def leaf(c: dict[str, Any]) -> str:
        return f"(.fold {pidx[tuple(c['perm'])]} {id_of[c['target']]})"

    t = leaf(ch[len(vs)])
    for i in reversed(range(len(vs))):
        t = f"(.node {vs[i]} {leaf(ch[i])} {t})"
    return t


def generate_dag(
    state_path: str,
    outdir: str,
    chunk: int = 64,
    pchunk: int = 64,
    chunks_per_data: int = 32,
    chunks_per_ok: int = 16,
    pchunks_per_ok: int = 16,
    allow_partial: bool = False,
    bank_path: str | None = None,
    module_name: str | None = None,
) -> dict[str, Any]:
    """Generate modular Z2SymDAG Lean certificate files from a ktsym state JSON."""
    for pname, pval in [
        ("chunk", chunk),
        ("pchunk", pchunk),
        ("chunks_per_data", chunks_per_data),
        ("chunks_per_ok", chunks_per_ok),
        ("pchunks_per_ok", pchunks_per_ok),
    ]:
        if pval <= 0:
            raise ValueError(f"--{pname.replace('_', '-')} must be > 0, got {pval}")

    with open(state_path, "r", encoding="utf-8") as f:
        st = json.load(f)

    r = int(st["r"])
    K = st.get("K", [])
    reps: list[dict[str, Any]] = st["reps"]
    stages_list: list[dict[str, Any]] = st["stages"]
    if not reps:
        raise ValueError("state JSON has no reps")

    stages_by_rep: dict[str, dict[str, Any]] = {}
    for s in stages_list:
        rid = s["rep"]
        if rid in stages_by_rep:
            raise ValueError(f"duplicate stage for rep {rid}")
        stages_by_rep[rid] = s

    # Validate rep statuses
    unfinished = [x["id"] for x in reps if x["status"] not in ("drat", "expanded")]
    if unfinished and not allow_partial:
        raise ValueError(
            f"unfinished reps: {len(unfinished)} (e.g. {unfinished[:5]}); "
            "pass --allow-partial only for benchmarking incomplete snapshots"
        )

    for x in reps:
        if x["status"] == "expanded" and x["id"] not in stages_by_rep:
            raise ValueError(f"expanded rep {x['id']} has no stage entry")
        # Validate cube packing round-trip
        pk = pack_cube(x["cube"])
        if unpack_cube(pk) != x["cube"]:
            raise ValueError(f"pack/unpack round-trip mismatch on {x['id']}")

    # Reverse-topological sort
    ordered, id_of = reverse_topo_order(reps, stages_by_rep)
    rep_by_id = {x["id"]: x for x in ordered}

    # Locate root (level 0, empty cube)
    root_candidates = [x for x in ordered if x["level"] == 0 and x["cube"] == []]
    if len(root_candidates) != 1:
        raise ValueError(
            f"expected exactly 1 level-0 empty-cube root rep, found {len(root_candidates)}"
        )
    root_rep = root_candidates[0]
    root_id = id_of[root_rep["id"]]

    # Optional blocking-clause bank
    bank_clauses: list[list[int]] | None = None
    leaf_clauses: dict[str, list[int]] = {}
    if bank_path is not None:
        bank_clauses, leaf_clauses = load_bank(bank_path, rep_by_id)
        # Also pick up inline rep["bank_ids"] if present
        for x in ordered:
            inline_ids = x.get("bank_ids")
            if inline_ids:
                for idx in inline_ids:
                    if not isinstance(idx, int) or isinstance(idx, bool) or idx < 0 or idx >= len(bank_clauses):
                        raise ValueError(
                            f"rep {x['id']} bank_ids entry {idx!r} out of range [0, {len(bank_clauses)})"
                        )
                merged = list(leaf_clauses.get(x["id"], []))
                for idx in inline_ids:
                    if idx not in merged:
                        merged.append(idx)
                leaf_clauses[x["id"]] = merged

    # Collect unique permutations in deterministic encounter order (over ordered expanded nodes)
    pidx: dict[tuple[int, ...], int] = {}
    for x in ordered:
        if x["status"] == "expanded":
            for ch in stages_by_rep[x["id"]]["children"]:
                pt = tuple(ch["perm"])
                if len(pt) != 14:
                    raise ValueError(f"permutation for {x['id']} must have length 14, got {len(pt)}")
                pidx.setdefault(pt, len(pidx))
    plist = sorted(pidx, key=pidx.__getitem__)

    dag_chunks = [ordered[i:i + chunk] for i in range(0, len(ordered), chunk)]
    perm_chunks = [plist[i:i + pchunk] for i in range(0, len(plist), pchunk)]

    is_partial_bench = allow_partial
    if module_name is not None:
        M = module_name
        R = module_name[2:] if module_name.startswith("Z2") and len(module_name) > 2 else module_name
    elif is_partial_bench:
        M = f"Z2R{r:02d}DagBench"
        R = f"R{r:02d}DagBench"
    else:
        M = f"Z2R{r:02d}Dag"
        R = f"R{r:02d}Dag"

    g_var = f"g{r}"
    F_var = f"F{r}"
    ps_var = f"ps{r}"
    dag_var = f"dag{r}"
    bank_var = f"bank{r}"
    cubes_var = f"r{r:02d}Cubes"
    leaves_var = f"r{r:02d}Leaves"
    thm_name = f"no_r{r:02d}_bench" if is_partial_bench else f"no_r{r:02d}"

    n_drat_real = sum(1 for x in ordered if x["status"] == "drat")
    n_expanded = sum(1 for x in ordered if x["status"] == "expanded")
    n_synthetic = len(ordered) - n_drat_real - n_expanded
    n_leaves_total = n_drat_real + n_synthetic

    partial_banner = ""
    if is_partial_bench:
        partial_banner = (
            f"  WARNING: PARTIAL BENCHMARK SNAPSHOT (--allow-partial).\n"
            f"  {n_synthetic} unfinished reps were encoded as synthetic `.drat []` leaves\n"
            f"  (real DRAT: {n_drat_real}, expanded: {n_expanded}, synthetic leaves: {n_synthetic}).\n"
            f"  For benchmarking only — NOT a completed K-type refutation certificate.\n"
        )

    HDR = (
        f"namespace Matrix99\n"
        f"open ConwayOrbit ConwayCNF\n\n"
        f"namespace Z2Block\n"
        f"namespace {R}\n"
        f"open SymTree SymCert SymDAG KType KTypeV2 KTypeNF Cuts\n"
    )
    FTR = (
        f"\nend {R}\n"
        f"end Z2Block\n"
        f"end Matrix99\n"
    )

    conway_dir = os.path.join(outdir, "Conway")
    os.makedirs(conway_dir, exist_ok=True)
    emitted_files: list[str] = []

    def write_mod(rel_path: str, content: str) -> None:
        full = os.path.join(outdir, rel_path)
        with open(full, "w", encoding="utf-8") as fh:
            fh.write(content)
        emitted_files.append(full)

    # 1. Perms module
    pmod = f"{M}Perms"
    plines = [
        f"/- {M}: permutation table and parameters (generated by gen_dag.py). -/",
        "import Conway.Z2SymDAG",
        "",
        HDR,
        f"def {g_var} : List Bool := KType.repTab.getD {r} []",
        f"def {F_var} : CNF := (cnfZ2K2 {r}).2",
        f"theorem good{r} : Good {g_var} {F_var} := good_cnfZ2K2 {r}",
        "",
        f"def dB : Nat := {chunk}",
        f"def pB : Nat := {pchunk}",
        "",
    ]
    for ci, pc in enumerate(perm_chunks):
        plines.append(f"def pChunk{ci} : Array (List Nat) := #[")
        plines.append("  " + ",\n  ".join(_fmt_int_list(list(q)) for q in pc))
        plines.append("]\n")
    pchunk_names = ", ".join(f"pChunk{ci}" for ci in range(len(perm_chunks)))
    plines.append(f"def {ps_var} : PermChunks := #[{pchunk_names}]")
    write_mod(os.path.join("Conway", f"{pmod}.lean"), "\n".join(plines) + "\n" + FTR)

    # 2. Data<i> modules (flat import of Perms for parallel/low-RAM compilation)
    def fmt_node(x: dict[str, Any]) -> str:
        pk = pack_cube(x["cube"])
        if x["status"] == "expanded":
            return f"⟨{pk}, .split ({_fmt_dtree(stages_by_rep[x['id']], pidx, id_of)})⟩"
        ids = leaf_clauses.get(x["id"], []) if bank_clauses is not None else []
        return f"⟨{pk}, .drat {_fmt_int_list(ids)}⟩"

    dmods: list[str] = []
    for di in range(0, len(dag_chunks), chunks_per_data):
        d_idx = di // chunks_per_data
        dname = f"{M}Data{d_idx}"
        dlines = [
            f"/- {M}: DAG data part {d_idx} (chunks {di}..{min(di + chunks_per_data, len(dag_chunks)) - 1}, generated by gen_dag.py). -/",
            f"import Conway.{pmod}",
            "",
            HDR,
        ]
        for ci in range(di, min(di + chunks_per_data, len(dag_chunks))):
            dlines.append(f"def dChunk{ci} : Array DAGNode := #[")
            dlines.append("  " + ",\n  ".join(fmt_node(x) for x in dag_chunks[ci]))
            dlines.append("]\n")
        write_mod(os.path.join("Conway", f"{dname}.lean"), "\n".join(dlines) + "\n" + FTR)
        dmods.append(dname)

    # 3. Dag module (assembles DAGChunks, rootId/rootNode, optional bank, dratCubes/dratLeaves)
    dagmod = f"{M}Dag"
    dag_imports = [f"import Conway.{dm}" for dm in dmods] if dmods else [f"import Conway.{pmod}"]
    root_chunk = root_id // chunk
    root_off = root_id % chunk
    daglines = [
        f"/- {M}: assembled chunked DAG ({len(ordered)} nodes, {len(dag_chunks)} chunks, dB={chunk}). -/",
        *dag_imports,
        "",
        HDR,
        f"def {dag_var} : DAGChunks := #[",
        "  " + ", ".join(f"dChunk{ci}" for ci in range(len(dag_chunks))),
        "]",
        "",
        f"def rootId : Nat := {root_id}",
        f"def rootNode : DAGNode := dChunk{root_chunk}[{root_off}]!",
        "",
        f"def {cubes_var} : List (List Lit) := dratCubes {dag_var}",
    ]
    if bank_clauses is not None:
        daglines.append(f"def {leaves_var} : List (List Lit × List Nat) := dratLeaves {dag_var}")
        daglines.append("")
        if bank_clauses:
            daglines.append(f"def {bank_var} : Array Clause := #[")
            daglines.append("  " + ",\n  ".join(_fmt_int_list(cl) for cl in bank_clauses))
            daglines.append("]")
        else:
            daglines.append(f"def {bank_var} : Array Clause := #[]")
    write_mod(os.path.join("Conway", f"{dagmod}.lean"), "\n".join(daglines) + "\n" + FTR)

    # 4. OkP<j> modules (permutation chunk kernel checks + local balanced RangeOK)
    okp_mods: list[str] = []
    okp_ranges: list[str] = []
    for oi in range(0, len(perm_chunks), pchunks_per_ok):
        o_idx = oi // pchunks_per_ok
        lo = oi
        hi = min(oi + pchunks_per_ok, len(perm_chunks))
        oname = f"{M}OkP{o_idx}"
        olines = [
            f"/- {M}: permutation kernel checks part {o_idx} (chunks {lo}..{hi - 1}). -/",
            f"import Conway.{pmod}",
            "",
            HDR,
        ]
        for ci in range(lo, hi):
            olines.append(
                f"theorem okP{ci} : permChunkOK {g_var} {ps_var} {ci} = true := by decide +kernel\n"
            )
        rterms = [f"(range_single okP{ci})" for ci in range(lo, hi)]
        olines.append(
            f"theorem okPRange{o_idx} : RangeOK (fun c => permChunkOK {g_var} {ps_var} c = true) "
            f"{lo} {hi} :="
        )
        olines.append(f"  {build_balanced_range(rterms, lo)}")
        write_mod(os.path.join("Conway", f"{oname}.lean"), "\n".join(olines) + "\n" + FTR)
        okp_mods.append(oname)
        okp_ranges.append(f"okPRange{o_idx}")

    # 5. Ok<j> modules (DAG chunk kernel checks + local balanced RangeOK)
    ok_mods: list[str] = []
    ok_ranges: list[str] = []
    for oi in range(0, len(dag_chunks), chunks_per_ok):
        o_idx = oi // chunks_per_ok
        lo = oi
        hi = min(oi + chunks_per_ok, len(dag_chunks))
        oname = f"{M}Ok{o_idx}"
        olines = [
            f"/- {M}: DAG kernel checks part {o_idx} (chunks {lo}..{hi - 1}). -/",
            f"import Conway.{dagmod}",
            "",
            HDR,
        ]
        for ci in range(lo, hi):
            olines.append(
                f"theorem okD{ci} : chunkOK {ps_var} pB {dag_var} dB {ci} = true := by decide +kernel\n"
            )
        rterms = [f"(range_single okD{ci})" for ci in range(lo, hi)]
        olines.append(
            f"theorem okDRange{o_idx} : RangeOK (fun c => chunkOK {ps_var} pB {dag_var} dB c = true) "
            f"{lo} {hi} :="
        )
        olines.append(f"  {build_balanced_range(rterms, lo)}")
        write_mod(os.path.join("Conway", f"{oname}.lean"), "\n".join(olines) + "\n" + FTR)
        ok_mods.append(oname)
        ok_ranges.append(f"okDRange{o_idx}")

    # 6. Main theorem module
    main_imports = [f"import Conway.{dagmod}"] + [f"import Conway.{m}" for m in okp_mods + ok_mods]
    mode_desc = (
        f"blocking-clause bank mode (`none_of_dag`, {len(bank_clauses)} bank clauses)"
        if bank_clauses is not None
        else "pure-DRAT mode (`none_of_dag_pure`)"
    )
    mlines = [
        "/-",
        f"  Conway/{M}.lean  (generated by scripts/ktype_sym/gen_dag.py)",
        "",
        f"  K-type r{r:02d} (K = edge-pairs {K}) as a chunked Array DAG certificate (Conway/Z2SymDAG.lean):",
        f"  {len(ordered)} nodes ({n_expanded} expanded, {n_drat_real} DRAT leaves, {n_synthetic} synthetic),",
        f"  {len(plist)} perms, {len(dag_chunks)} DAG chunks (dB={chunk}), {len(perm_chunks)} perm chunks (pB={pchunk}).",
        f"  Mode: {mode_desc}.",
        partial_banner.rstrip("\n") if partial_banner else "  Complete state snapshot (0 unfinished reps).",
        "",
        "  Status: PROVED (choice-free) as an implication where `#print axioms` is a subset of",
        "  [propext, Quot.sound].  External DRAT refutations (and `hBank` if --bank) are hypotheses.",
        "-/",
        *main_imports,
        "",
        HDR,
        f"theorem psOK : ∀ c, c < {ps_var}.size → permChunkOK {g_var} {ps_var} c = true :=",
        f"  all_of_range {build_balanced_range(okp_ranges, 0)}",
        "",
        f"theorem dagOK : ∀ c, c < {dag_var}.size → chunkOK {ps_var} pB {dag_var} dB c = true :=",
        f"  all_of_range {build_balanced_range(ok_ranges, 0)}",
        "",
    ]
    if len(dag_chunks) >= 256:
        rec_depth = max(4096, len(dag_chunks) * 4 + chunk * 4)
        mlines.append(f"set_option maxRecDepth {rec_depth} in")
    mlines.extend([
        f"theorem root_get : chunkGet? {dag_var} dB rootId = some rootNode := rfl",
        "theorem root_cube : rootNode.cube = 0 := rfl",
        "",
    ])
    if bank_clauses is None:
        mlines.extend([
            f"theorem {thm_name} (hD : ∀ c ∈ {cubes_var}, ¬ Satisfiable ({F_var} ++ units c)) :",
            f"    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ kvec X = KType.repTab.getD {r} [] :=",
            f"  none_of_dag_pure good{r} psOK dagOK hD root_get root_cube",
        ])
    else:
        mlines.extend([
            f"theorem {thm_name}",
            f"    (hBank : ∀ (i : Nat) (cl : Clause), {bank_var}[i]? = some cl → SoundClause {g_var} cl)",
            f"    (hD : ∀ leaf ∈ {leaves_var},",
            f"      ¬ Satisfiable ({F_var} ++ selectClauses {bank_var} leaf.2 ++ units leaf.1)) :",
            f"    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ kvec X = KType.repTab.getD {r} [] :=",
            f"  none_of_dag good{r} psOK dagOK hBank hD root_get root_cube",
        ])
    write_mod(
        os.path.join("Conway", f"{M}.lean"),
        "\n".join(mlines) + "\n" + FTR + f"\n#print axioms Matrix99.Z2Block.{R}.{thm_name}\n",
    )

    # 7. Cube exporter Txt.lean
    if bank_clauses is None:
        txt_src = f"""import Conway.{dagmod}

/-!
`lake env lean --run {M}Txt.lean [OUT]` writes the cubes of `{R}.{cubes_var}`, one per line.
Each cube CNF is `(cnfZ2K2 {r}).2 ++ units c`.
-/

open Matrix99.Z2Block.{R}

def main (args : List String) : IO Unit := do
  let out := args.head?.getD "r{r:02d}_cubes.txt"
  let s := String.join ({cubes_var}.map fun c => String.intercalate " " (c.map toString) ++ "\\n")
  IO.FS.writeFile out s
  IO.println s!"wrote {{out}}  cubes {{{cubes_var}.length}}"
"""
    else:
        txt_src = f"""import Conway.{dagmod}

/-!
`lake env lean --run {M}Txt.lean [OUT_CUBES] [OUT_BANK_IDS]` writes the cubes of `{R}.{leaves_var}`,
one per line, and (if a second argument is provided) the corresponding bank clause IDs per line.
-/

open Matrix99.Z2Block.{R}

def main (args : List String) : IO Unit := do
  let out := args.head?.getD "r{r:02d}_cubes.txt"
  let s := String.join ({leaves_var}.map fun lf => String.intercalate " " (lf.1.map toString) ++ "\\n")
  IO.FS.writeFile out s
  match args.drop 1 with
  | idsOut :: _ =>
      let idsStr := String.join ({leaves_var}.map fun lf => String.intercalate " " (lf.2.map toString) ++ "\\n")
      IO.FS.writeFile idsOut idsStr
      IO.println s!"wrote {{out}} and {{idsOut}}  leaves {{{leaves_var}.length}}"
  | [] =>
      IO.println s!"wrote {{out}}  leaves {{{leaves_var}.length}}"
"""
    write_mod(f"{M}Txt.lean", txt_src)

    return {
        "r": r,
        "module_base": M,
        "namespace": R,
        "theorem": f"Matrix99.Z2Block.{R}.{thm_name}",
        "nodes": len(ordered),
        "expanded": n_expanded,
        "drat_leaves": n_drat_real,
        "synthetic_leaves": n_synthetic,
        "total_leaves": n_leaves_total,
        "perms": len(plist),
        "chunk_size": chunk,
        "pchunk_size": pchunk,
        "dag_chunks": len(dag_chunks),
        "perm_chunks": len(perm_chunks),
        "data_mods": dmods,
        "ok_mods": ok_mods,
        "okp_mods": okp_mods,
        "perms_mod": pmod,
        "dag_mod": dagmod,
        "root_id": root_id,
        "bank_clauses": len(bank_clauses) if bank_clauses is not None else 0,
        "allow_partial": allow_partial,
        "files": emitted_files,
        "drat_cubes": [x["cube"] for x in ordered if x["status"] != "expanded"],
    }


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(
        description="Generate modular Lean 4 Z2SymDAG certificates from a ktsym state JSON."
    )
    ap.add_argument("state", help="Path to ktsym <state.json>")
    ap.add_argument("outdir", help="Output root directory (writes Conway/<M>*.lean and <M>Txt.lean)")
    ap.add_argument("--chunk", type=int, default=64, help="DAG chunk size dB (default: 64)")
    ap.add_argument("--pchunk", type=int, default=64, help="Perm chunk size pB (default: 64)")
    ap.add_argument(
        "--chunks-per-data", type=int, default=32, help="DAG chunks per Data<i> module (default: 32)"
    )
    ap.add_argument(
        "--chunks-per-ok", type=int, default=16, help="DAG chunks per Ok<j> module (default: 16)"
    )
    ap.add_argument(
        "--pchunks-per-ok", type=int, default=16, help="Perm chunks per OkP<j> module (default: 16)"
    )
    ap.add_argument(
        "--allow-partial",
        action="store_true",
        help="Treat unfinished reps as synthetic `.drat []` leaves (benchmark mode only)",
    )
    ap.add_argument(
        "--bank",
        default=None,
        help="Optional blocking-clause bank JSON file (emits `none_of_dag` instead of `none_of_dag_pure`)",
    )
    ap.add_argument(
        "--name",
        default=None,
        help="Optional Lean module base name override (default: Z2R<r>Dag or Z2R<r>DagBench)",
    )
    return ap.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    try:
        info = generate_dag(
            state_path=args.state,
            outdir=args.outdir,
            chunk=args.chunk,
            pchunk=args.pchunk,
            chunks_per_data=args.chunks_per_data,
            chunks_per_ok=args.chunks_per_ok,
            pchunks_per_ok=args.pchunks_per_ok,
            allow_partial=args.allow_partial,
            bank_path=args.bank,
            module_name=args.name,
        )
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    print(
        f"generated {info['module_base']}: nodes={info['nodes']} "
        f"(expanded={info['expanded']}, drat={info['drat_leaves']}, synthetic={info['synthetic_leaves']}), "
        f"perms={info['perms']}, dag_chunks={info['dag_chunks']} (dB={info['chunk_size']}), "
        f"perm_chunks={info['perm_chunks']} (pB={info['pchunk_size']}), "
        f"data_mods={len(info['data_mods'])}, ok_mods={len(info['ok_mods'])}, "
        f"okp_mods={len(info['okp_mods'])}, files={len(info['files'])}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
