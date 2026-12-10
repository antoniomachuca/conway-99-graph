#!/usr/bin/env python3
"""Forensic Criterion 2 + Criterion 5 full 2,848/2,848 closure verifier for Conway r00 (K = empty).

Audits and cross-checks:
  1. Metadata (`r00_all_2848_meta.tsv`): exact `expected_blocks` (default 2,848) rows,
     IDs `0..N-1`, valid strata (`star`, `single_arc`, `kneser0`).
  2. Run 1 Part A (`runs/run1_e1_d1`, `engine1_d1_v2_gcc`):
     - `summary.tsv` and matching `blocks/b_XXXX.log`: `MODE D1`, `ORDER d1`, `SELFTEST ok`,
       `EXIT 0`, `survivors == 0`, `uncertified_float_rejects == 0`, `sum(hist) == nodes`,
       `TOTAL 1 <nodes> 0`, `TIME_S >= 0`, exact match with `summary.tsv`.
     - Optional SHA-256 verification of `SNAPSHOT_20261205.sha256` (`--verify-parta-snapshot`).
  3. Run 1 Part B (`runs/run1_e1v3_d1`, `engine1_d1_v3_gcc`):
     - Expected bid queue from `--partb-bids-file` (`data/run1_remaining_lpt_bids.txt`, 2,386 bids).
     - Strict mode (default): every expected bid appears exactly once in `summary.tsv` and
       `blocks/b_XXXX.log`; zero `.tmp` and zero `.err` files; no unexpected logs.
     - Every log parses strictly with `MODE D1`, `ORDER d1`, `SELFTEST ok`, `EXIT 0`,
       `survivors == 0`, `uncertified_float_rejects == 0`, `V3COUNTERS` with active Run 1 flags
       (`msS_exact == 1`, `hasse == 2`, `mate_sylv == 1`, `corank0 == 1`, `unfactored == 0`),
       and exact consistency with `summary.tsv`.
     - Optional `--write-partb-snapshot <path>` writes `RUN1_V3_SNAPSHOT.sha256`
       (`len(expected_partb) + 1` entries: sorted `blocks/b_*.log` + `summary.tsv`), strictly
       forbidden under `--partial-ok` and written atomically only if all checks pass.
     - Optional `--verify-partb-snapshot <path>` verifies an existing Part B SHA-256 manifest.
  4. Run 2 (`runs/run2_e2v5b_d1`, `engine2_d1_v5b_gcc`):
     - Complete `{0..N-1}` in `summary.tsv` and `blocks/b_XXXX.log`, zero `.tmp`/`.err`,
       `survivors == 0`, `unfactored_large_cofactors == 0`, `w15_r13_kill_verdicts == 0`,
       `uncertified_float_rejects == 0` (if present), exact consistency with `summary.tsv`.
     - Optional SHA-256 verification of `RUN2_SNAPSHOT.sha256` (`--verify-run2-snapshot`).
  5. Disjoint union & exhaustive cross-pool verification:
     - `PartA_bids` disjoint from `PartB_expected` and `PartA_bids U PartB_expected == {0..N-1}`
       (and in strict mode `PartA_bids U PartB_actual == {0..N-1}` with exact stratum counts).
     - `survivors == 0` agreement across all audited blocks (`2,848/2,848` in strict mode).
     - Part A (`v2`) vs Run 2 (`v5b`): exact `D0/D1/D2` match and `v2_nodes >= v5b_nodes`.
     - Part B (`v3`) vs Run 2 (`v5b`): exact `D0, D1, D2, D4, D5, D6, D7` match, `e1_D3 >= e2_D3`,
       and exact `(hash, nodes, maxd)` match whenever `e1_D3 == e2_D3`. Reports exact match count,
       conservative dead-`D3` count, and total `D3` delta.
  6. `--partial-ok` mode:
     - Allows live read-only dry-runs on an in-progress Part B directory (allows incomplete Part B
       queue, in-flight `.tmp` files, and completed-on-disk logs not yet flushed to `summary.tsv`),
       while STILL failing closed on any `.err` file, parse error, nonzero survivor, wrong v3 flag,
       Part A/B overlap, or cross-check violation. Refuses snapshot writes and emits
       `FULL_2848_AUDIT_STATUS PARTIAL_OK` instead of `PASS`.
"""
from __future__ import annotations

import argparse
import hashlib
import os
import re
import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

EXPECTED_SUMMARY_HEADER = "bid\tstratum\tnodes\tmaxd\tsurvivors\thash\ttime_s\thist"
VALID_STRATA = ("star", "single_arc", "kneser0")
RE_BLOCK_LOG = re.compile(r"^b_(\d{4,})\.log$")
REQUIRED_V3_FLAGS: tuple[tuple[str, int], ...] = (
    ("msS_exact", 1),
    ("hasse", 2),
    ("mate_sylv", 1),
    ("corank0", 1),
    ("unfactored", 0),
)


@dataclass(frozen=True)
class SummaryRow:
    bid: int
    stratum: str
    nodes: int
    maxd: int
    survivors: int
    hash_str: str
    time_s: float
    hist: tuple[int, ...]


@dataclass(frozen=True)
class ParsedBlockLog:
    engine_kind: str  # "e1_v2", "e1_v3", or "e2_v5"
    nodes: int
    maxd: int
    survivors: int
    hash_str: str
    hist: tuple[int, ...]
    time_s: float
    kv: dict[str, int]
    has_selftest_ok: bool
    has_exit0: bool
    mode: str | None
    order: str | None


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def atomic_write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(text, encoding="utf-8")
    os.replace(tmp, path)


def load_meta(path: Path, expected_blocks: int, errors: list[str]) -> dict[int, str]:
    if not path.is_file():
        errors.append(f"meta file missing: {path}")
        return {}
    lines = path.read_text(encoding="utf-8").splitlines()
    if not lines or not lines[0].startswith("bid\torig_idx\tstratum\t"):
        errors.append(f"meta header unexpected in {path}: {lines[0] if lines else '<empty>'!r}")
        return {}
    meta: dict[int, str] = {}
    for lineno, line in enumerate(lines[1:], start=2):
        if not line.strip():
            continue
        parts = line.split("\t")
        if len(parts) < 3:
            errors.append(f"meta line {lineno}: too few columns")
            continue
        try:
            bid = int(parts[0])
        except ValueError:
            errors.append(f"meta line {lineno}: invalid bid {parts[0]!r}")
            continue
        stratum = parts[2]
        if stratum not in VALID_STRATA:
            errors.append(f"meta line {lineno}: unexpected stratum {stratum!r}")
        if bid in meta:
            errors.append(f"meta line {lineno}: duplicate bid {bid}")
        meta[bid] = stratum
    expected_set = set(range(expected_blocks))
    if set(meta.keys()) != expected_set:
        missing = sorted(expected_set - set(meta.keys()))
        extra = sorted(set(meta.keys()) - expected_set)
        errors.append(
            f"meta bid set mismatch: count={len(meta)} expected={expected_blocks} "
            f"missing={missing[:10]} extra={extra[:10]}"
        )
    return meta


def load_bids_file(path: Path, expected_blocks: int, errors: list[str]) -> list[int]:
    if not path.is_file():
        errors.append(f"Part B bids file missing: {path}")
        return []
    bids: list[int] = []
    seen: set[int] = set()
    for lineno, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        s = raw.strip()
        if not s:
            continue
        try:
            bid = int(s)
        except ValueError:
            errors.append(f"Part B bids file line {lineno}: invalid bid {s!r}")
            continue
        if bid < 0 or bid >= expected_blocks:
            errors.append(f"Part B bids file line {lineno}: bid={bid} out of range [0, {expected_blocks})")
            continue
        if bid in seen:
            errors.append(f"Part B bids file line {lineno}: duplicate bid={bid}")
            continue
        seen.add(bid)
        bids.append(bid)
    if not bids:
        errors.append(f"Part B bids file is empty: {path}")
    return bids


def load_summary_tsv(
    path: Path,
    label: str,
    meta: dict[int, str],
    errors: list[str],
) -> dict[int, SummaryRow]:
    if not path.is_file():
        errors.append(f"{label}: summary.tsv missing: {path}")
        return {}
    lines = path.read_text(encoding="utf-8").splitlines()
    if not lines:
        errors.append(f"{label}: summary.tsv is empty")
        return {}
    if lines[0].strip() != EXPECTED_SUMMARY_HEADER:
        errors.append(f"{label}: unexpected summary.tsv header: {lines[0]!r}")
        return {}

    rows: dict[int, SummaryRow] = {}
    for lineno, line in enumerate(lines[1:], start=2):
        if not line.strip():
            continue
        parts = line.split("\t")
        if len(parts) != 8:
            errors.append(f"{label}: summary.tsv line {lineno}: expected 8 columns, got {len(parts)}")
            continue
        try:
            bid = int(parts[0])
            stratum = parts[1]
            nodes = int(parts[2])
            maxd = int(parts[3])
            survivors = int(parts[4])
            hash_str = parts[5].strip()
            time_s = float(parts[6])
            hist = tuple(int(x) for x in parts[7].split())
        except ValueError as e:
            errors.append(f"{label}: summary.tsv line {lineno}: parse error ({e})")
            continue

        if bid in rows:
            errors.append(f"{label}: summary.tsv duplicate bid={bid} at line {lineno}")
            continue
        if bid not in meta:
            errors.append(f"{label}: summary.tsv unknown bid={bid} at line {lineno}")
        elif meta[bid] != stratum:
            errors.append(
                f"{label}: summary.tsv bid={bid} stratum={stratum!r} != meta {meta[bid]!r}"
            )
        if len(hist) != 8:
            errors.append(f"{label}: summary.tsv bid={bid} hist len={len(hist)} != 8")
        elif sum(hist) != nodes:
            errors.append(f"{label}: summary.tsv bid={bid} sum(hist)={sum(hist)} != nodes={nodes}")
        if nodes <= 0:
            errors.append(f"{label}: summary.tsv bid={bid} non-positive nodes={nodes}")
        if time_s < 0:
            errors.append(f"{label}: summary.tsv bid={bid} negative time_s={time_s}")
        if survivors != 0:
            errors.append(f"{label}: summary.tsv bid={bid} NONZERO survivors={survivors}")

        rows[bid] = SummaryRow(
            bid=bid,
            stratum=stratum,
            nodes=nodes,
            maxd=maxd,
            survivors=survivors,
            hash_str=hash_str,
            time_s=time_s,
            hist=hist,
        )
    return rows


def parse_block_log_strict(path: Path, expected_kind: str) -> tuple[ParsedBlockLog | None, list[str]]:
    """Strictly parse a single block log (`e1_v2`, `e1_v3`, or `e2_v5`)."""
    errs: list[str] = []
    if not path.is_file():
        return None, [f"missing log file: {path}"]
    text = path.read_text(encoding="utf-8", errors="replace")
    lines = text.splitlines()

    r_lines: list[str] = []
    total_v5_lines: list[str] = []
    total_e1_lines: list[str] = []
    time_s: float | None = None
    has_selftest_ok = False
    has_exit0 = False
    has_v3_counters = False
    mode: str | None = None
    order: str | None = None
    kv: dict[str, int] = {}

    for line in lines:
        s = line.strip()
        if not s:
            continue
        if s.startswith("R 0 "):
            r_lines.append(s)
        elif s.startswith("TOTAL ") and "| TIME_S " in s:
            total_v5_lines.append(s)
        elif s.startswith("TOTAL "):
            total_e1_lines.append(s)
        elif s.startswith("TIME_S "):
            parts = s.split()
            if len(parts) >= 2:
                try:
                    time_s = float(parts[1])
                except ValueError:
                    errs.append(f"invalid TIME_S line: {s!r}")
        elif s.startswith("SELFTEST ok"):
            has_selftest_ok = True
        elif s == "EXIT 0":
            has_exit0 = True
        elif s.startswith("MODE "):
            parts = s.split()
            if len(parts) == 2:
                mode = parts[1]
        elif s.startswith("ORDER "):
            parts = s.split()
            if len(parts) == 2:
                order = parts[1]
        elif s.startswith("COUNTERS ") or s.startswith("V3COUNTERS "):
            if s.startswith("V3COUNTERS "):
                has_v3_counters = True
            toks = s.split()[1:]
            if len(toks) % 2 != 0:
                errs.append(f"odd token count in {s.split()[0]} line")
            else:
                for i in range(0, len(toks), 2):
                    try:
                        kv[toks[i]] = int(toks[i + 1])
                    except ValueError:
                        errs.append(f"non-int counter {toks[i]}={toks[i+1]!r}")

    if len(r_lines) != 1:
        errs.append(f"expected exactly 1 'R 0 ...' line, found {len(r_lines)}")
        return None, errs

    r_parts = r_lines[0].split()
    if len(r_parts) != 14 or r_parts[0] != "R" or r_parts[1] != "0":
        errs.append(f"malformed R line (need 14 tokens): {r_lines[0]!r}")
        return None, errs
    try:
        nodes = int(r_parts[2])
        maxd = int(r_parts[3])
        survivors = int(r_parts[4])
        hash_str = r_parts[5]
        hist = tuple(int(x) for x in r_parts[6:14])
    except ValueError as e:
        errs.append(f"non-integer field in R line: {e}")
        return None, errs

    if sum(hist) != nodes:
        errs.append(f"R line sum(hist)={sum(hist)} != nodes={nodes}")
    if survivors != 0:
        errs.append(f"NONZERO survivors={survivors} in R line")

    if expected_kind == "e2_v5":
        if len(total_v5_lines) != 1:
            errs.append(f"expected exactly 1 v5 TOTAL|TIME_S line, found {len(total_v5_lines)}")
            return None, errs
        segs = [seg.strip() for seg in total_v5_lines[0].split("|")]
        if len(segs) < 3:
            errs.append(f"malformed v5 TOTAL line: {total_v5_lines[0]!r}")
            return None, errs
        t_parts = segs[0].split()
        if len(t_parts) != 4 or t_parts[0] != "TOTAL":
            errs.append(f"malformed TOTAL segment: {segs[0]!r}")
        else:
            try:
                t_roots, t_nodes, t_surv = int(t_parts[1]), int(t_parts[2]), int(t_parts[3])
                if t_roots != 1:
                    errs.append(f"TOTAL roots={t_roots} != 1")
                if t_nodes != nodes:
                    errs.append(f"TOTAL nodes={t_nodes} != R nodes={nodes}")
                if t_surv != survivors or t_surv != 0:
                    errs.append(f"TOTAL surv={t_surv} mismatch/nonzero")
            except ValueError as e:
                errs.append(f"invalid TOTAL numbers: {e}")

        ts_parts = segs[1].split()
        if len(ts_parts) != 2 or ts_parts[0] != "TIME_S":
            errs.append(f"malformed TIME_S segment: {segs[1]!r}")
        else:
            try:
                time_s = float(ts_parts[1])
            except ValueError as e:
                errs.append(f"invalid TIME_S float: {e}")

        for tok in " ".join(segs[2:]).split():
            if "=" not in tok:
                errs.append(f"malformed counter token {tok!r}")
                continue
            k, v = tok.split("=", 1)
            try:
                kv[k] = int(v)
            except ValueError:
                errs.append(f"non-int counter {k}={v!r}")

        if "unfactored_large_cofactors" not in kv:
            errs.append("missing counter unfactored_large_cofactors")
        elif kv["unfactored_large_cofactors"] != 0:
            errs.append(f"NONZERO unfactored_large_cofactors={kv['unfactored_large_cofactors']}")

        if "w15_r13_kill_verdicts" not in kv:
            errs.append("missing counter w15_r13_kill_verdicts")
        elif kv["w15_r13_kill_verdicts"] != 0:
            errs.append(f"NONZERO w15_r13_kill_verdicts={kv['w15_r13_kill_verdicts']}")

        if kv.get("unfactored", 0) != 0:
            errs.append(f"NONZERO unfactored={kv['unfactored']}")
        if kv.get("uncertified_float_rejects", 0) != 0:
            errs.append(f"NONZERO uncertified_float_rejects={kv['uncertified_float_rejects']}")

    elif expected_kind in ("e1_v2", "e1_v3"):
        if not has_selftest_ok:
            errs.append("missing 'SELFTEST ok' line")
        if not has_exit0:
            errs.append("missing 'EXIT 0' line")
        if mode != "D1":
            errs.append(f"unexpected MODE={mode!r} (expected 'D1')")
        if order != "d1":
            errs.append(f"unexpected ORDER={order!r} (expected 'd1')")
        if time_s is None:
            errs.append("missing 'TIME_S' line")
        if len(total_e1_lines) != 1:
            errs.append(f"expected exactly 1 'TOTAL ...' line, found {len(total_e1_lines)}")
        else:
            t_parts = total_e1_lines[0].split()
            if len(t_parts) != 4:
                errs.append(f"malformed TOTAL line: {total_e1_lines[0]!r}")
            else:
                try:
                    t_roots, t_nodes, t_surv = int(t_parts[1]), int(t_parts[2]), int(t_parts[3])
                    if t_roots != 1 or t_nodes != nodes or t_surv != 0:
                        errs.append(
                            f"TOTAL mismatch: roots={t_roots} nodes={t_nodes} (R={nodes}) surv={t_surv}"
                        )
                except ValueError as e:
                    errs.append(f"invalid TOTAL numbers: {e}")

        if "uncertified_float_rejects" not in kv:
            errs.append("missing counter uncertified_float_rejects")
        elif kv["uncertified_float_rejects"] != 0:
            errs.append(f"NONZERO uncertified_float_rejects={kv['uncertified_float_rejects']}")

        if expected_kind == "e1_v3":
            if not has_v3_counters:
                errs.append("missing V3COUNTERS line")
            for k, expected_val in REQUIRED_V3_FLAGS:
                if k not in kv:
                    errs.append(f"missing V3COUNTERS field {k}")
                elif kv[k] != expected_val:
                    errs.append(f"V3COUNTERS {k}={kv[k]} != {expected_val}")
        else:
            if "unfactored" in kv and kv["unfactored"] != 0:
                errs.append(f"NONZERO unfactored={kv['unfactored']}")
    else:
        errs.append(f"unknown expected_kind={expected_kind!r}")

    if time_s is None or time_s < 0:
        errs.append(f"invalid or missing time_s={time_s}")
        return None, errs

    parsed = ParsedBlockLog(
        engine_kind=expected_kind,
        nodes=nodes,
        maxd=maxd,
        survivors=survivors,
        hash_str=hash_str,
        hist=hist,
        time_s=time_s,
        kv=kv,
        has_selftest_ok=has_selftest_ok,
        has_exit0=has_exit0,
        mode=mode,
        order=order,
    )
    return parsed, errs


def verify_snapshot(
    snapshot_path: Path,
    base_dir: Path,
    required_relpaths: set[str],
    errors: list[str],
    require_exact_count: int | None = None,
) -> int:
    if not snapshot_path.is_file():
        errors.append(f"snapshot file missing: {snapshot_path}")
        return 0
    seen: set[str] = set()
    checked = 0
    for lineno, line in enumerate(snapshot_path.read_text(encoding="utf-8").splitlines(), start=1):
        if not line.strip():
            continue
        m = re.match(r"^([0-9a-f]{64})  (.+)$", line)
        if not m:
            errors.append(f"snapshot {snapshot_path.name} line {lineno}: malformed entry {line!r}")
            continue
        expected_hex, rel = m.group(1), m.group(2)
        if rel in seen:
            errors.append(f"snapshot {snapshot_path.name} line {lineno}: duplicate entry {rel}")
            continue
        seen.add(rel)
        target = base_dir / rel
        if not target.is_file():
            errors.append(f"snapshot {snapshot_path.name}: missing file on disk: {rel}")
            continue
        actual_hex = sha256_file(target)
        if actual_hex != expected_hex:
            errors.append(
                f"snapshot {snapshot_path.name}: SHA-256 mismatch for {rel} "
                f"(expected {expected_hex[:16]}..., got {actual_hex[:16]}...)"
            )
            continue
        checked += 1

    missing_from_snap = sorted(required_relpaths - seen)
    if missing_from_snap:
        errors.append(
            f"snapshot {snapshot_path.name}: missing {len(missing_from_snap)} required files "
            f"(e.g. {missing_from_snap[:5]})"
        )
    if require_exact_count is not None and len(seen) != require_exact_count:
        errors.append(
            f"snapshot {snapshot_path.name}: entry count={len(seen)} != expected {require_exact_count}"
        )
    return checked


def audit_pool_directory(
    run_dir: Path,
    label: str,
    expected_kind: str,
    meta: dict[int, str],
    expected_bids: set[int] | None,
    partial_ok: bool,
    forbid_tmp: bool,
    forbid_err: bool,
    allow_extra_disk_logs: bool,
    errors: list[str],
    notes: list[str],
) -> tuple[dict[int, SummaryRow], dict[int, ParsedBlockLog]]:
    sum_rows = load_summary_tsv(run_dir / "summary.tsv", label, meta, errors)
    blocks_dir = run_dir / "blocks"
    if not blocks_dir.is_dir():
        errors.append(f"{label}: blocks directory missing: {blocks_dir}")
        return sum_rows, {}

    disk_log_bids: set[int] = set()
    tmp_files: list[str] = []
    err_files: list[str] = []
    for entry in sorted(blocks_dir.iterdir()):
        name = entry.name
        if name.endswith(".tmp"):
            tmp_files.append(name)
        elif name.endswith(".err"):
            err_files.append(name)
        else:
            m = RE_BLOCK_LOG.match(name)
            if m:
                disk_log_bids.add(int(m.group(1)))

    if err_files and forbid_err:
        errors.append(f"{label}: found {len(err_files)} .err files (e.g. {err_files[:5]})")
    if tmp_files:
        if forbid_tmp:
            errors.append(f"{label}: found {len(tmp_files)} leftover .tmp files (e.g. {tmp_files[:5]})")
        elif partial_ok:
            notes.append(f"NOTE ({label}): {len(tmp_files)} in-flight .tmp files present during partial check")
        else:
            notes.append(f"NOTE ({label}): {len(tmp_files)} archived leftover .tmp files (not in summary.tsv)")

    sum_bids = set(sum_rows.keys())
    if expected_bids is not None:
        extra_sum = sorted(sum_bids - expected_bids)
        if extra_sum:
            errors.append(f"{label}: summary.tsv has {len(extra_sum)} unexpected bids (e.g. {extra_sum[:10]})")
        extra_disk = sorted(disk_log_bids - expected_bids)
        if extra_disk:
            errors.append(f"{label}: blocks/ has {len(extra_disk)} unexpected log files (e.g. {extra_disk[:10]})")
        if not partial_ok:
            missing_sum = sorted(expected_bids - sum_bids)
            missing_disk = sorted(expected_bids - disk_log_bids)
            if missing_sum:
                errors.append(f"{label}: summary.tsv missing {len(missing_sum)} bids (e.g. {missing_sum[:10]})")
            if missing_disk:
                errors.append(f"{label}: blocks/ missing {len(missing_disk)} log files (e.g. {missing_disk[:10]})")
        else:
            in_sum_not_disk = sorted(sum_bids - disk_log_bids)
            if in_sum_not_disk:
                errors.append(
                    f"{label}: {len(in_sum_not_disk)} bids in summary.tsv missing blocks/*.log "
                    f"(e.g. {in_sum_not_disk[:10]})"
                )
            in_disk_not_sum = sorted(disk_log_bids - sum_bids)
            if in_disk_not_sum:
                notes.append(
                    f"NOTE ({label}): {len(in_disk_not_sum)} completed blocks/*.log not yet in summary.tsv "
                    f"(live pool flush race; e.g. {in_disk_not_sum[:5]})"
                )
    else:
        in_sum_not_disk = sorted(sum_bids - disk_log_bids)
        in_disk_not_sum = sorted(disk_log_bids - sum_bids)
        if in_sum_not_disk:
            errors.append(
                f"{label}: {len(in_sum_not_disk)} bids in summary.tsv missing blocks/*.log "
                f"(e.g. {in_sum_not_disk[:10]})"
            )
        if in_disk_not_sum:
            msg = (
                f"{label}: {len(in_disk_not_sum)} blocks/*.log files omitted from summary.tsv "
                f"(e.g. {in_disk_not_sum[:10]})"
            )
            if allow_extra_disk_logs:
                notes.append(
                    f"NOTE ({label}): {len(in_disk_not_sum)} archived blocks/*.log files omitted from summary.tsv "
                    f"(e.g. {in_disk_not_sum[:10]}; excluded from Part A summary)"
                )
            else:
                errors.append(msg)

    parsed_logs: dict[int, ParsedBlockLog] = {}
    if expected_bids is not None and not partial_ok:
        bids_to_check = sorted(expected_bids)
    else:
        bids_to_check = sorted(sum_bids)

    for bid in bids_to_check:
        log_path = blocks_dir / f"b_{bid:04d}.log"
        parsed, perrs = parse_block_log_strict(log_path, expected_kind)
        if perrs:
            for e in perrs:
                errors.append(f"{label} bid={bid} ({log_path.name}): {e}")
        if parsed is None:
            continue
        parsed_logs[bid] = parsed
        srow = sum_rows.get(bid)
        if srow is not None:
            if (
                srow.nodes != parsed.nodes
                or srow.maxd != parsed.maxd
                or srow.survivors != parsed.survivors
                or srow.hash_str != parsed.hash_str
                or srow.hist != parsed.hist
            ):
                errors.append(
                    f"{label} bid={bid}: summary.tsv disagrees with {log_path.name} "
                    f"(sum nodes={srow.nodes} hash={srow.hash_str} hist={srow.hist} "
                    f"vs log nodes={parsed.nodes} hash={parsed.hash_str} hist={parsed.hist})"
                )
            if abs(srow.time_s - parsed.time_s) > 1e-2:
                errors.append(
                    f"{label} bid={bid}: summary.tsv time_s={srow.time_s} != log time_s={parsed.time_s}"
                )

    return sum_rows, parsed_logs


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Full 2,848/2,848 Criterion 2 + Criterion 5 closure verifier (Run 1 Part A + Part B vs Run 2)."
    )
    ap.add_argument("--run1-parta-dir", required=True, help="Path to Run 1 Part A dir (e.g. runs/run1_e1_d1).")
    ap.add_argument("--run1-partb-dir", required=True, help="Path to Run 1 Part B dir (e.g. runs/run1_e1v3_d1).")
    ap.add_argument("--run2-dir", required=True, help="Path to Run 2 dir (e.g. runs/run2_e2v5b_d1).")
    ap.add_argument("--meta", required=True, help="Path to r00_all_2848_meta.tsv.")
    ap.add_argument(
        "--partb-bids-file",
        required=True,
        help="Path to expected Part B bid list (e.g. data/run1_remaining_lpt_bids.txt).",
    )
    ap.add_argument("--expected-blocks", type=int, default=2848, help="Total catalog blocks (default: 2848).")
    ap.add_argument("--verify-parta-snapshot", default=None, help="Verify Run 1 Part A SHA-256 snapshot.")
    ap.add_argument("--verify-partb-snapshot", default=None, help="Verify existing Run 1 Part B SHA-256 snapshot.")
    ap.add_argument("--verify-run2-snapshot", default=None, help="Verify Run 2 SHA-256 snapshot.")
    ap.add_argument(
        "--write-partb-snapshot",
        default=None,
        help="Write Run 1 Part B RUN1_V3_SNAPSHOT.sha256 (strict mode only, after all checks pass).",
    )
    ap.add_argument("--write-report", default=None, help="Optional path to save full text audit report.")
    ap.add_argument(
        "--allow-extra-parta-disk-logs",
        action="store_true",
        help="Allow extra archived blocks/*.log in Part A not listed in Part A summary.tsv.",
    )
    ap.add_argument(
        "--partial-ok",
        action="store_true",
        help="Allow incomplete Part B dry-run (checks all completed Part B rows; forbids writing snapshots).",
    )
    args = ap.parse_args(argv)

    parta_dir = Path(args.run1_parta_dir).resolve()
    partb_dir = Path(args.run1_partb_dir).resolve()
    run2_dir = Path(args.run2_dir).resolve()
    meta_path = Path(args.meta).resolve()
    partb_bids_path = Path(args.partb_bids_file).resolve()
    expected_blocks = args.expected_blocks
    all_bids = set(range(expected_blocks))

    errors: list[str] = []
    notes: list[str] = []
    out_lines: list[str] = []

    def emit(line: str = "") -> None:
        out_lines.append(line)
        print(line)

    if args.partial_ok and args.write_partb_snapshot:
        errors.append("--write-partb-snapshot is forbidden with --partial-ok")

    meta = load_meta(meta_path, expected_blocks, errors)
    partb_expected_list = load_bids_file(partb_bids_path, expected_blocks, errors)
    partb_expected_set = set(partb_expected_list)

    # 1. Audit Run 2 (always strict & complete)
    r2_sum, r2_logs = audit_pool_directory(
        run2_dir,
        label="RUN2",
        expected_kind="e2_v5",
        meta=meta,
        expected_bids=all_bids,
        partial_ok=False,
        forbid_tmp=True,
        forbid_err=True,
        allow_extra_disk_logs=False,
        errors=errors,
        notes=notes,
    )

    # 2. Audit Run 1 Part A (archived v2)
    r1a_sum, r1a_logs = audit_pool_directory(
        parta_dir,
        label="RUN1_PARTA",
        expected_kind="e1_v2",
        meta=meta,
        expected_bids=None,
        partial_ok=False,
        forbid_tmp=False,
        forbid_err=False,
        allow_extra_disk_logs=args.allow_extra_parta_disk_logs,
        errors=errors,
        notes=notes,
    )

    # 3. Audit Run 1 Part B (v3)
    r1b_sum, r1b_logs = audit_pool_directory(
        partb_dir,
        label="RUN1_PARTB",
        expected_kind="e1_v3",
        meta=meta,
        expected_bids=partb_expected_set if partb_expected_set else None,
        partial_ok=args.partial_ok,
        forbid_tmp=not args.partial_ok,
        forbid_err=True,
        allow_extra_disk_logs=False,
        errors=errors,
        notes=notes,
    )

    # 4. Disjoint union checks: Part A (v2) |_| Part B (v3) == {0..N-1}
    parta_bids = set(r1a_sum.keys())
    partb_actual_bids = set(r1b_sum.keys())

    overlap_expected = sorted(parta_bids & partb_expected_set)
    if overlap_expected:
        errors.append(
            f"PARTITION: Part A overlaps Part B expected queue on {len(overlap_expected)} bids "
            f"(e.g. {overlap_expected[:10]})"
        )
    union_expected = parta_bids | partb_expected_set
    if union_expected != all_bids:
        missing_u = sorted(all_bids - union_expected)
        extra_u = sorted(union_expected - all_bids)
        errors.append(
            f"PARTITION: Part A U Part B_expected != {{0..{expected_blocks-1}}} "
            f"(missing={len(missing_u)} {missing_u[:10]}, extra={len(extra_u)} {extra_u[:10]})"
        )

    overlap_actual = sorted(parta_bids & partb_actual_bids)
    if overlap_actual:
        errors.append(
            f"PARTITION: Part A overlaps completed Part B on {len(overlap_actual)} bids "
            f"(e.g. {overlap_actual[:10]})"
        )
    if not args.partial_ok:
        union_actual = parta_bids | partb_actual_bids
        if union_actual != all_bids:
            missing_act = sorted(all_bids - union_actual)
            errors.append(
                f"PARTITION: Part A U Part B_actual incomplete: {len(union_actual)}/{expected_blocks} "
                f"(missing={len(missing_act)} e.g. {missing_act[:10]})"
            )

    # 5. Snapshot verifications
    snap_a_checked = 0
    if args.verify_parta_snapshot:
        req_a = {f"blocks/b_{b:04d}.log" for b in parta_bids} | {"summary.tsv"}
        snap_a_checked = verify_snapshot(
            Path(args.verify_parta_snapshot).resolve(), parta_dir, req_a, errors
        )

    snap_2_checked = 0
    if args.verify_run2_snapshot:
        req_2 = {f"blocks/b_{b:04d}.log" for b in all_bids} | {"summary.tsv"}
        snap_2_checked = verify_snapshot(
            Path(args.verify_run2_snapshot).resolve(),
            run2_dir,
            req_2,
            errors,
            require_exact_count=expected_blocks + 1,
        )

    snap_b_checked = 0
    if args.verify_partb_snapshot:
        req_b = {f"blocks/b_{b:04d}.log" for b in partb_expected_set} | {"summary.tsv"}
        snap_b_checked = verify_snapshot(
            Path(args.verify_partb_snapshot).resolve(),
            partb_dir,
            req_b,
            errors,
            require_exact_count=len(partb_expected_set) + 1,
        )

    # 6. Exhaustive cross-check Part A (v2) vs Run 2 (v5b)
    parta_d012_match = 0
    parta_nodes_ge = 0
    for bid in sorted(parta_bids):
        row1 = r1a_sum[bid]
        row2 = r2_sum.get(bid)
        if row2 is None:
            errors.append(f"CROSS_CHECK_PARTA bid={bid}: missing from Run 2")
            continue
        if row1.survivors != 0 or row2.survivors != 0:
            errors.append(
                f"CROSS_CHECK_PARTA bid={bid}: nonzero survivors (E1={row1.survivors}, E2={row2.survivors})"
            )
        if row1.hist[:3] != row2.hist[:3]:
            errors.append(
                f"CROSS_CHECK_PARTA bid={bid}: D0/D1/D2 mismatch (E1={row1.hist[:3]} vs E2={row2.hist[:3]})"
            )
        else:
            parta_d012_match += 1
        if row1.nodes < row2.nodes:
            errors.append(
                f"CROSS_CHECK_PARTA bid={bid}: v2_nodes={row1.nodes} < v5b_nodes={row2.nodes}"
            )
        else:
            parta_nodes_ge += 1

    # 7. Exhaustive cross-check Part B (v3) vs Run 2 (v5b)
    partb_exact_match = 0
    partb_conserv_d3 = 0
    partb_d3_delta_total = 0
    partb_d3_delta_max = 0
    partb_d3_delta_max_bid: int | None = None
    partb_e1_cpu_s = 0.0
    partb_e2_cpu_s = 0.0
    for bid in sorted(partb_actual_bids):
        row1 = r1b_sum[bid]
        row2 = r2_sum.get(bid)
        if row2 is None:
            errors.append(f"CROSS_CHECK_PARTB bid={bid}: missing from Run 2")
            continue
        if row1.survivors != 0 or row2.survivors != 0:
            errors.append(
                f"CROSS_CHECK_PARTB bid={bid}: nonzero survivors (E1={row1.survivors}, E2={row2.survivors})"
            )
        bad_depths = [i for i in (0, 1, 2, 4, 5, 6, 7) if row1.hist[i] != row2.hist[i]]
        if bad_depths:
            errors.append(
                f"CROSS_CHECK_PARTB bid={bid}: depth mismatch at {bad_depths} "
                f"(E1={row1.hist} vs E2={row2.hist})"
            )
            continue
        d3_diff = row1.hist[3] - row2.hist[3]
        if d3_diff < 0:
            errors.append(
                f"CROSS_CHECK_PARTB bid={bid}: E1_D3 < E2_D3 (d3_diff={d3_diff}; "
                f"E1={row1.hist[3]} vs E2={row2.hist[3]})"
            )
            continue
        partb_e1_cpu_s += row1.time_s
        partb_e2_cpu_s += row2.time_s
        if d3_diff == 0:
            if row1.hash_str == row2.hash_str and row1.nodes == row2.nodes and row1.maxd == row2.maxd:
                partb_exact_match += 1
            else:
                errors.append(
                    f"CROSS_CHECK_PARTB bid={bid}: D3 equal but hash/nodes/maxd differ "
                    f"(E1 hash={row1.hash_str} nodes={row1.nodes} maxd={row1.maxd} "
                    f"vs E2 hash={row2.hash_str} nodes={row2.nodes} maxd={row2.maxd})"
                )
        else:
            partb_conserv_d3 += 1
            partb_d3_delta_total += d3_diff
            if d3_diff > partb_d3_delta_max:
                partb_d3_delta_max = d3_diff
                partb_d3_delta_max_bid = bid

    # 8. Emit forensic report
    mode_tag = "PARTIAL DRY-RUN" if args.partial_ok else "STRICT FULL CLOSURE"
    emit(f"=== CONWAY r00 FULL 2,848/2,848 CLOSURE VERIFICATION ({mode_tag}) ===")
    emit(f"meta:           {meta_path} ({len(meta)} blocks)")
    emit(f"run1_parta_dir: {parta_dir}")
    emit(f"run1_partb_dir: {partb_dir}")
    emit(f"run2_dir:       {run2_dir}")
    emit(f"partb_bids:     {partb_bids_path} ({len(partb_expected_set)} expected bids)")
    emit(
        f"counts:         run2={len(r2_logs)}/{expected_blocks} "
        f"run1_partA={len(r1a_logs)} run1_partB={len(r1b_logs)}/{len(partb_expected_set)} "
        f"run1_union={len(parta_bids | partb_actual_bids)}/{expected_blocks}"
    )
    if args.verify_parta_snapshot:
        emit(f"parta_snapshot_verified: {snap_a_checked} files ({args.verify_parta_snapshot})")
    if args.verify_partb_snapshot:
        emit(f"partb_snapshot_verified: {snap_b_checked} files ({args.verify_partb_snapshot})")
    if args.verify_run2_snapshot:
        emit(f"run2_snapshot_verified:  {snap_2_checked} files ({args.verify_run2_snapshot})")

    if r2_logs:
        r2_nodes = sum(x.nodes for x in r2_logs.values())
        r2_cpu = sum(x.time_s for x in r2_logs.values())
        r2_unf = sum(x.kv.get("unfactored_large_cofactors", 0) for x in r2_logs.values())
        r2_r13 = sum(x.kv.get("w15_r13_kill_verdicts", 0) for x in r2_logs.values())
        emit(
            f"run2_totals:       nodes={r2_nodes:,} survivors=0 "
            f"cpu_s={r2_cpu:.2f} ({r2_cpu/3600:.2f} cpu-h) "
            f"unfactored_large_cofactors={r2_unf} w15_r13_kill_verdicts={r2_r13}"
        )
    if r1a_logs:
        r1a_nodes = sum(x.nodes for x in r1a_logs.values())
        r1a_cpu = sum(x.time_s for x in r1a_logs.values())
        r1a_ufr = sum(x.kv.get("uncertified_float_rejects", 0) for x in r1a_logs.values())
        emit(
            f"run1_partA_totals: nodes={r1a_nodes:,} survivors=0 "
            f"cpu_s={r1a_cpu:.2f} ({r1a_cpu/3600:.2f} cpu-h) "
            f"uncertified_float_rejects={r1a_ufr}"
        )
    if r1b_logs:
        r1b_nodes = sum(x.nodes for x in r1b_logs.values())
        r1b_cpu = sum(x.time_s for x in r1b_logs.values())
        r1b_ufr = sum(x.kv.get("uncertified_float_rejects", 0) for x in r1b_logs.values())
        r1b_unf = sum(x.kv.get("unfactored", 0) for x in r1b_logs.values())
        emit(
            f"run1_partB_totals: nodes={r1b_nodes:,} survivors=0 "
            f"cpu_s={r1b_cpu:.2f} ({r1b_cpu/3600:.2f} cpu-h) "
            f"uncertified_float_rejects={r1b_ufr} unfactored={r1b_unf}"
        )

    emit("\n=== CROSS-POOL VERIFICATION ===")
    emit(
        f"Part A (v2 vs v5b, {len(parta_bids)} blocks): "
        f"both_zero_surv={len(parta_bids)} D012_exact_match={parta_d012_match}/{len(parta_bids)} "
        f"v2_nodes_ge_v5b={parta_nodes_ge}/{len(parta_bids)}"
    )
    ratio_b = partb_e1_cpu_s / partb_e2_cpu_s if partb_e2_cpu_s > 0 else 0.0
    max_d3_str = (
        f"+{partb_d3_delta_max} (bid={partb_d3_delta_max_bid})"
        if partb_d3_delta_max_bid is not None
        else "0"
    )
    emit(
        f"Part B (v3 vs v5b, {len(partb_actual_bids)}/{len(partb_expected_set)} blocks): "
        f"exact_match={partb_exact_match} conservative_d3={partb_conserv_d3} "
        f"total_d3_delta=+{partb_d3_delta_total} max_d3_delta={max_d3_str} "
        f"v3/v5b_cpu_ratio={ratio_b:.2f}x"
    )

    emit("\n=== PER-STRATUM BREAKDOWN ===")
    emit(
        f"{'stratum':<12} {'meta':>6} {'r2':>6} {'r1A_v2':>7} "
        f"{'r1B_exp':>7} {'r1B_ok':>7} {'r1_tot':>7} {'r2_cpu_h':>10} {'r1_cpu_h':>10}"
    )
    by_s = defaultdict(lambda: [0, 0, 0, 0, 0, 0, 0.0, 0.0])
    for bid, st in sorted(meta.items()):
        by_s[st][0] += 1
        if bid in r2_sum:
            by_s[st][1] += 1
            by_s[st][6] += r2_sum[bid].time_s
        if bid in r1a_sum:
            by_s[st][2] += 1
            by_s[st][5] += 1
            by_s[st][7] += r1a_sum[bid].time_s
        if bid in partb_expected_set:
            by_s[st][3] += 1
        if bid in r1b_sum:
            by_s[st][4] += 1
            by_s[st][5] += 1
            by_s[st][7] += r1b_sum[bid].time_s
    for st in VALID_STRATA:
        if st not in by_s:
            continue
        mc, r2c, r1ac, r1be, r1bo, r1t, r2s, r1s = by_s[st]
        emit(
            f"{st:<12} {mc:6d} {r2c:6d} {r1ac:7d} "
            f"{r1be:7d} {r1bo:7d} {r1t:7d} {r2s/3600:10.2f} {r1s/3600:10.2f}"
        )

    if notes:
        emit("\n=== NOTES ===")
        for n in notes:
            emit(n)

    if errors:
        emit(f"\n=== ERRORS ({len(errors)}) ===")
        for e in errors[:50]:
            emit(f"FAIL: {e}")
        if len(errors) > 50:
            emit(f"... ({len(errors) - 50} more errors suppressed)")
        emit("\nFULL_2848_AUDIT_STATUS FAIL")
        if args.write_report:
            atomic_write_text(Path(args.write_report), "\n".join(out_lines) + "\n")
        return 1

    if args.write_partb_snapshot:
        snap_path = Path(args.write_partb_snapshot).resolve()
        block_paths = [partb_dir / "blocks" / f"b_{b:04d}.log" for b in sorted(partb_expected_set)]
        snap_lines: list[str] = []
        for p in block_paths + [partb_dir / "summary.tsv"]:
            rel = p.relative_to(partb_dir).as_posix()
            snap_lines.append(f"{sha256_file(p)}  {rel}")
        atomic_write_text(snap_path, "\n".join(snap_lines) + "\n")
        emit(f"\nWROTE_PARTB_SNAPSHOT {snap_path} ({len(snap_lines)} entries)")

    status_token = "PARTIAL_OK" if args.partial_ok else "PASS"
    emit(f"\nFULL_2848_AUDIT_STATUS {status_token}")
    if args.write_report:
        atomic_write_text(Path(args.write_report), "\n".join(out_lines) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
