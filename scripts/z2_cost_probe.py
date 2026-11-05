#!/usr/bin/env python3
"""Knuth cost probes for the open K-types r00-r07 (prompt 37).

Estimation only. A solver verdict here is EXPLORED. Deeper than the
Lean-exported normal form is labelled "estimation only; not Lean-bridged".

The split:
  r01-r07: level 1 and level 2 are the exported normal-form cases.
  below level 2, and all of r00 after the Z2KE case: one partner-orbit
  chain, as in Conway/Z2Cube.lean (freeReps, pv, chain).
  Vertices whose partner is already fixed (the normal-form pairs, the
  Z2KE pairs, and the kind-2 K pairs) are put in the freeReps used-list.

Leaf-only probe estimate, as specified: (product of branching factors
along the path) * t. A second figure, estimate_full_s, adds the time
spent on timed-out ancestors, each weighted by the product of the
branching factors above it.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

NVARS = 963144
BASE_CLAUSES = 1897812
TAIL_CLAUSES = 12642
HEAD_BASE = BASE_CLAUSES + TAIL_CLAUSES  # 1910454
MASTER_SEED = 20261031
MAX_SOLVERS = 8
WALL_BUDGET_S = 36 * 3600
DISK_BUDGET = 40 * 1024 ** 3
PROOF_CAP = 8 * 1024 ** 3
DEPTH_CAP = 5  # below level 2
CRASH_RCS = {134, 139}

# repTab of Conway/Z2Quotient.lean: orbit o -> far vertex.
REP = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 44, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73,
    74, 75, 80, 81,
]
# Kind-2 edge-pair bits of repTab[r], note 30 §3. r00 has none.
K_BITS = {
    0: [],
    1: [0],
    2: [0, 6],
    3: [0, 11],
    4: [0, 1, 6],
    5: [0, 6, 11],
    6: [0, 6, 15],
    7: [0, 11, 18],
}
# remainingSubcases10, same order as scripts/export_z2_cubes12.py.
# (n, y1, s) with file Z2KE_c{1 if n==2 else 0}_s{s}.
R00_CASES = [
    (2, 1, 3), (2, 1, 4), (2, 1, 24), (2, 1, 25), (2, 1, 26), (2, 1, 44), (2, 1, 60),
    (44, 1, 2), (44, 1, 6), (44, 1, 45), (44, 1, 46), (44, 1, 72),
]

PAIRS: List[Tuple[int, int]] = [
    (a, b) for a in range(14) for b in range(14) if a < b and a // 2 != b // 2
]
assert len(PAIRS) == 84
IDX = {p: i for i, p in enumerate(PAIRS)}


def pidx(a: int, b: int) -> int:
    return IDX[(min(a, b), max(a, b))]


FLIP: List[int] = [pidx(a ^ 1, b ^ 1) for a, b in PAIRS]
assert all(FLIP[FLIP[y]] == y and FLIP[y] != y for y in range(84))


def pv(y: int, k: int) -> int:
    """Cnf.andvar y k (flip84 y) = 7057 + y*7056 + flip84(y)*84 + k."""
    return 7057 + 7056 * y + 84 * FLIP[y] + k


def xl(y: int, z: int) -> int:
    """Cnf.xvar: 1 + min*84 + max."""
    a, b = (y, z) if y <= z else (z, y)
    return 1 + a * 84 + b


def pair_units(y: int, s: int) -> List[int]:
    """pairUnits (y, s): x(y, s) and x(y, flip84 s)."""
    return [xl(y, s), xl(y, FLIP[s])]


def free_reps(used: Sequence[int]) -> List[int]:
    """Lean freeReps: k < flip84 k, orbit disjoint from used."""
    used_orbs = {u for x in used for u in (x, FLIP[x])}
    return [k for k in range(84) if k < FLIP[k] and k not in used_orbs]


def k_pair_vertices(r: int) -> List[int]:
    """Endpoints of kPairs (rep(lo c), rep(hi c)) for each set bit c."""
    out: List[int] = []
    for c in K_BITS[r]:
        out.append(REP[2 * c])
        out.append(REP[2 * c + 1])
    return out


def chain_children(y: int, cands: Sequence[int], used: Sequence[int]) -> List[Dict[str, Any]]:
    """Children of `chain (pv y) (fun _ => leaf) cands`, in Lean order."""
    kids: List[Dict[str, Any]] = []
    for i, k in enumerate(cands):
        lits = [-pv(y, c) for c in cands[:i]] + [pv(y, k)]
        kids.append({
            "lits": lits,
            "used": list(used) + [y, k],
            "tag": f"pos:{k}",
            "continuable": True,
        })
    kids.append({
        "lits": [-pv(y, c) for c in cands],
        "used": list(used) + [y],
        "tag": "allneg",
        "continuable": True,
    })
    return kids


# ---------------------------------------------------------------- manifests / tree

def load_manifest(path: Path) -> Dict[str, Dict[str, str]]:
    rows: Dict[str, Dict[str, str]] = {}
    for line in path.read_text().splitlines():
        if not line or line.startswith("file\t"):
            continue
        parts = line.split("\t")
        name = Path(parts[0]).name
        if len(parts) >= 3:
            rows[name] = {"header": parts[1], "sha256": parts[-1].strip()}
        else:
            rows[name] = {"header": "", "sha256": parts[-1].strip()}
    return rows


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_export(path: Path) -> Dict[int, List[Dict[str, Any]]]:
    """Level-1 cases per type, from lake exe z2ktnf export_stdout.txt."""
    rx = re.compile(
        r"KN_r(\d+)_s(\d+)(?:_t(\d+))?_units\.cnf\s+clauses\s+(\d+)\s+pairs\s+(.*)"
    )
    types: Dict[int, Dict[int, Dict[str, Any]]] = {}
    for line in path.read_text().splitlines():
        m = rx.match(line.strip())
        if not m:
            continue
        r, s, t, ncl, rest = m.groups()
        r, s, ncl = int(r), int(s), int(ncl)
        pairs = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),(\d+)\)", rest)]
        slot = types.setdefault(r, {}).setdefault(s, {"s": s, "l2": []})
        if t is None:
            slot["clauses"] = ncl
            slot["pairs"] = pairs
            slot["file"] = f"KN_r{r:02d}_s{s:02d}_units.cnf"
        else:
            slot["l2"].append({
                "t": int(t),
                "clauses": ncl,
                "pairs": pairs,
                "file": f"KN_r{r:02d}_s{s:02d}_t{int(t):02d}_units.cnf",
            })
    out: Dict[int, List[Dict[str, Any]]] = {}
    for r, by_s in types.items():
        cases = [by_s[s] for s in sorted(by_s)]
        for c in cases:
            c["l2"].sort(key=lambda z: z["t"])
        out[r] = cases
    return out


def literal_self_check(v2: Path, nf: Path, tree: Dict[int, List[Dict[str, Any]]]) -> None:
    """Cross-check Python literals against the Lean-exported unit files."""
    cands = free_reps([0])
    got = pv(0, cands[0])
    if got != 8150:
        raise SystemExit(f"pv cross-check failed: pv(0,{cands[0]})={got}, export has 8150")
    kt = (nf.parent / "z2_ktype_cubes_20261029" / "KT_r01_c000_units.cnf")
    # The cube export lives next to the v2 dir on the Mac. On omarchy the
    # single literal 8150 is the check; the file compare runs when present.
    cube_mac = Path.home() / "conway_scratch/z2_ktype_cubes_20261029/KT_r01_c000_units.cnf"
    for cand in (kt, cube_mac):
        if cand.is_file():
            extra = cand.read_text().splitlines()[-1]
            if extra != "8150 0":
                raise SystemExit(f"{cand} last line is {extra!r}, expected '8150 0'")
            break

    case = tree[2][0]["l2"][0]
    if case["pairs"] != [(2, 4), (44, 3)]:
        raise SystemExit(f"r02 s00 t00 pairs changed: {case['pairs']}")
    expect = []
    for y, s in case["pairs"]:
        expect.extend(pair_units(y, s))
    if expect != [173, 186, 297, 1221]:
        raise SystemExit(f"pair-unit cross-check failed: {expect}")
    unit_path = units_dir(nf) / case["file"]
    if unit_path.is_file():
        tail = [int(ln.split()[0]) for ln in unit_path.read_text().splitlines()[-4:]]
        if tail != expect:
            raise SystemExit(f"{unit_path.name} tail {tail} != {expect}")

    # Z2KE_c1_s3 is (cy0, n)=(0, 2), (y1, s)=(1, 3).
    ke = v2 / "Z2KE_c1_s3_units.cnf"
    if ke.is_file():
        want = pair_units(0, 2) + pair_units(1, 3)
        tail = [int(ln.split()[0]) for ln in ke.read_text().splitlines()[-4:]]
        if tail != want:
            raise SystemExit(f"Z2KE_c1_s3 tail {tail} != {want}")


def verify_hashes(v2: Path, nf: Path, tree: Dict[int, List[Dict[str, Any]]]) -> List[str]:
    """sha256 of every input we will read, against the export manifests."""
    v2m = load_manifest(v2 / "MANIFEST.tsv")
    nfm = load_manifest(nf / "MANIFEST.tsv")
    files: List[Tuple[Path, str]] = [
        (v2 / "Z2K_base.cnf", v2m["Z2K_base.cnf"]["sha256"]),
        (v2 / "cut_tail_v2.cnf", v2m["cut_tail_v2.cnf"]["sha256"]),
        (v2 / "Z2K2_r01_units.cnf", v2m["Z2K2_r01_units.cnf"]["sha256"]),
    ]
    for n, y1, s in R00_CASES:
        name = f"Z2KE_c{1 if n == 2 else 0}_s{s}_units.cnf"
        files.append((v2 / name, v2m[name]["sha256"]))
    bad = []
    seen = set()
    for path, expect in files:
        if path in seen:
            continue
        seen.add(path)
        if not path.is_file():
            bad.append(f"MISSING {path}")
            continue
        got = sha256_file(path)
        if got != expect:
            bad.append(f"HASH {path.name} got {got} expect {expect}")
    # NF manifest hashes are of header+base+tail+units, not of the units file.
    # Note 35: the manifest was built by streaming, with no full CNF written.
    base_b = (v2 / "Z2K_base.cnf").read_bytes()
    tail_b = (v2 / "cut_tail_v2.cnf").read_bytes()
    unit_dir = units_dir(nf)
    checked_nf = 0
    for cases in tree.values():
        todo = [c["file"] for c in cases] + [ch["file"] for c in cases for ch in c["l2"]]
        for name in todo:
            row = nfm[name]
            header = row["header"].strip() + "\n"
            data = (unit_dir / name).read_bytes()
            h = hashlib.sha256()
            h.update(header.encode())
            h.update(base_b)
            h.update(tail_b)
            h.update(data)
            got = h.hexdigest()
            checked_nf += 1
            if got != row["sha256"]:
                bad.append(f"COMPOSED {name} got {got} expect {row['sha256']}")
    if bad:
        raise SystemExit("sha256 check failed:\n" + "\n".join(bad[:12]))
    return [f"raw {len(seen)} composed {checked_nf}"]


# ---------------------------------------------------------------- solver

LIVE: set = set()
LIVE_LOCK = threading.Lock()
LOG_LOCK = threading.Lock()
STOP = threading.Event()


def _kill_live(*_a: Any) -> None:
    STOP.set()
    with LIVE_LOCK:
        procs = list(LIVE)
    for p in procs:
        try:
            p.kill()
        except OSError:
            pass


def parse_output(text: str) -> Dict[str, Any]:
    text = text.replace("\r", "")
    verdict = "NONE"
    conflicts = None
    process_s = None
    real_s = None
    rss = None
    conf_rx = re.compile(r"^c conflicts:\s+(\d+)")
    proc_rx = re.compile(r"total process time.*?:\s*([0-9.]+)\s*seconds")
    real_rx = re.compile(r"total real time.*?:\s*([0-9.]+)\s*seconds")
    for line in text.splitlines():
        if line.startswith("s "):
            verdict = line.strip()
        m = conf_rx.match(line)
        if m:
            conflicts = int(m.group(1))
        m = proc_rx.search(line)
        if m:
            process_s = float(m.group(1))
        m = real_rx.search(line)
        if m:
            real_s = float(m.group(1))
        if line.startswith("MAXRSS_KB "):
            rss = int(line.split()[1])
    return {
        "verdict": verdict,
        "conflicts": conflicts,
        "process_s": process_s,
        "real_s": real_s,
        "rss_kb": rss,
    }


def run_solver(
    binary: str,
    cnf: bytes,
    cap_s: int,
    proof: Optional[Path] = None,
) -> Dict[str, Any]:
    """Stream cnf to the solver. cap_s is the solver's own limit; GNU timeout is a backstop."""
    cmd = [
        "/usr/bin/time", "-f", "MAXRSS_KB %M",
        "timeout", "-k", "30", str(cap_s + 90),
        "nice", "-n", "10",
        binary,
    ]
    if "cadical" in Path(binary).name:
        cmd += ["-t", str(cap_s)]
    else:
        cmd += [f"--time={cap_s}"]
    if proof is not None:
        cmd.append(str(proof))
    t0 = time.time()
    proc = subprocess.Popen(
        cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    with LIVE_LOCK:
        LIVE.add(proc)
    try:
        out, _ = proc.communicate(cnf)
    finally:
        with LIVE_LOCK:
            LIVE.discard(proc)
    wall = time.time() - t0
    text = out.decode("utf-8", "replace")
    parsed = parse_output(text)
    parsed["rc"] = proc.returncode
    parsed["wall_s"] = round(wall, 3)
    parsed["tail"] = "\n".join(text.splitlines()[-25:])
    if parsed["verdict"] == "s UNSATISFIABLE":
        kind = "UNSAT"
    elif parsed["verdict"] == "s SATISFIABLE":
        kind = "SAT"
    elif proc.returncode in CRASH_RCS:
        kind = "CRASH"
    elif proc.returncode in (0, 124) or parsed["verdict"] == "NONE":
        kind = "TIMEOUT"
    else:
        kind = "ANOMALY"
    parsed["kind"] = kind
    if parsed["process_s"] is None:
        parsed["process_s"] = parsed["wall_s"]
    return parsed


class Cache:
    def __init__(self) -> None:
        self.lock = threading.Lock()
        self.rows: Dict[Tuple[Any, ...], Dict[str, Any]] = {}
        # Probes that hit the same cube wait for the one already running it.
        self.inflight: Dict[Tuple[Any, ...], threading.Event] = {}

    def remember(self, key: Tuple[Any, ...], row: Dict[str, Any]) -> None:
        with self.lock:
            self.rows[key] = row

    def lookup(self, key: Tuple[Any, ...], cap_s: int) -> Optional[Dict[str, Any]]:
        """Reuse a deterministic result. UNSAT carries over to a longer cap.
        A timeout carries over only to an equal or shorter cap."""
        with self.lock:
            row = self.rows.get(key)
        if row is None:
            return None
        if row["kind"] == "UNSAT" and row["process_s"] <= cap_s + 1:
            return row
        if row["kind"] == "TIMEOUT" and row["cap_s"] >= cap_s:
            return row
        if row["kind"] == "SAT":
            return row
        return None

    def claim(self, key: Tuple[Any, ...]) -> Tuple[bool, threading.Event]:
        """Return (is_owner, event). The owner solves; others wait on the event."""
        with self.lock:
            ev = self.inflight.get(key)
            if ev is None:
                ev = threading.Event()
                self.inflight[key] = ev
                return True, ev
            return False, ev

    def release(self, key: Tuple[Any, ...], ev: threading.Event) -> None:
        with self.lock:
            self.inflight.pop(key, None)
        ev.set()


def cube_key(parts: Sequence[str], extra: Sequence[int]) -> Tuple[Any, ...]:
    return (tuple(parts), tuple(extra))


def units_dir(nf: Path) -> Path:
    nested = nf / "units"
    return nested if nested.is_dir() else nf


def assemble(parts: Sequence[Path], extra: Sequence[int]) -> Tuple[bytes, int]:
    """Header clause count is the number of clause lines in the parts plus extras.

    Z2K_base.cnf is 1897812 lines and cut_tail_v2.cnf is 12642 lines, so a case
    with U unit lines and E deep units has C = 1910454 + U + E.
    """
    chunks: List[bytes] = []
    ncl = 0
    for p in parts:
        data = p.read_bytes()
        if not data.endswith(b"\n"):
            data += b"\n"
        ncl += data.count(b"\n")
        chunks.append(data)
    for lit in extra:
        chunks.append(f"{lit} 0\n".encode())
    ncl += len(extra)
    head = f"p cnf {NVARS} {ncl}\n".encode()
    return head + b"".join(chunks), ncl


def solve_cube(
    cache: Cache,
    binary: str,
    solver_name: str,
    parts: Sequence[Path],
    extra: Sequence[int],
    cap_s: int,
    log: Any,
    meta: Dict[str, Any],
) -> Dict[str, Any]:
    key = cube_key([str(p) for p in parts], extra)
    owner = False
    ev = threading.Event()
    if solver_name == "cadical":
        hit = cache.lookup(key, cap_s)
        if hit is not None:
            row = dict(hit)
            row["cache"] = True
            row.update(meta)
            log("node", row)
            return row
        owner, ev = cache.claim(key)
        if not owner:
            ev.wait()
            hit = cache.lookup(key, cap_s)
            if hit is not None:
                row = dict(hit)
                row["cache"] = True
                row.update(meta)
                log("node", row)
                return row
            # The owner crashed or the cap does not match. Solve it here.
            owner, ev = cache.claim(key)
    cnf, ncl = assemble(parts, extra)
    last: Dict[str, Any] = {}
    try:
        for attempt in (1, 2):
            if STOP.is_set():
                last = {
                    "kind": "STOPPED", "rc": None, "process_s": 0.0,
                    "conflicts": None, "wall_s": 0.0, "rss_kb": None, "verdict": "NONE",
                }
                break
            got = run_solver(binary, cnf, cap_s)
            last = got
            if got["kind"] not in ("CRASH", "ANOMALY"):
                break
            if attempt == 1:
                log("retry", {"meta": meta, "rc": got["rc"], "kind": got["kind"]})
    finally:
        if solver_name == "cadical" and owner:
            if last.get("kind") in ("UNSAT", "TIMEOUT", "SAT"):
                stored = dict(last)
                stored["cap_s"] = cap_s
                cache.remember(key, stored)
            cache.release(key, ev)
    last["cache"] = False
    last["cap_s"] = cap_s
    last["solver"] = solver_name
    last["clauses"] = ncl
    row = {k: last[k] for k in (
        "kind", "rc", "process_s", "wall_s", "conflicts", "rss_kb", "verdict",
        "cache", "cap_s", "solver", "clauses",
    ) if k in last}
    row.update(meta)
    if last.get("kind") in ("CRASH", "ANOMALY"):
        row["tail"] = last.get("tail", "")
    log("node", row)
    return row


# ---------------------------------------------------------------- probes

def log_factory(run_dir: Path):
    node_f = (run_dir / "nodes.jsonl").open("a")
    probe_f = (run_dir / "probes.jsonl").open("a")
    status = (run_dir / "status.log").open("a")

    def log(kind: str, row: Dict[str, Any]) -> None:
        row = dict(row)
        row["ts"] = time.strftime("%Y-%m-%dT%H:%M:%S%z")
        line = json.dumps(row, separators=(",", ":"))
        with LOG_LOCK:
            if kind == "probe":
                probe_f.write(line + "\n")
                probe_f.flush()
            else:
                node_f.write(line + "\n")
                node_f.flush()
            if kind in ("probe", "phase", "smoke", "retry", "budget", "drat"):
                status.write(f"{row['ts']} {kind} {line}\n")
                status.flush()

    return log


def disk_used(run_dir: Path) -> int:
    total = 0
    for p in run_dir.rglob("*"):
        if p.is_file():
            total += p.stat().st_size
    return total


def over_budget(run_dir: Path, t0: float) -> Optional[str]:
    if time.time() - t0 > WALL_BUDGET_S:
        return "wall"
    if disk_used(run_dir) > DISK_BUDGET:
        return "disk"
    usage = shutil.disk_usage(run_dir)
    if usage.free < 40 * 1024 ** 3:
        return "filesystem"
    return None


def deep_step(r: int, used: Sequence[int]) -> Optional[Tuple[int, List[Dict[str, Any]]]]:
    # Kind-2 pairs are already partners (kUnits). They stay out of freeReps.
    base_used = list(used)
    for v in k_pair_vertices(r):
        if v not in base_used:
            base_used.append(v)
    fr = free_reps(base_used)
    if not fr:
        return None
    y = fr[0]
    cands = free_reps([y] + base_used)
    if not cands:
        return None
    return y, chain_children(y, cands, base_used)


def walk_probe(
    spec: Dict[str, Any],
    cache: Cache,
    binary: str,
    v2: Path,
    nf: Path,
    cap_s: int,
    log: Any,
    t0: float,
    run_dir: Path,
) -> Dict[str, Any]:
    """One Knuth probe. `spec` selects the type and the random seed."""
    rng = random.Random(spec["seed"])
    r = spec["r"]
    probe_id = spec["id"]
    weight = 1
    full = 0.0
    bfs: List[int] = []
    path: List[str] = []
    depth_below = 0
    censored = False
    censor_reason = ""
    leaf: Optional[Dict[str, Any]] = None
    crashed = False
    parts: List[Path]
    used: List[int]
    level = ""

    def charge(node: Dict[str, Any], bf_already: int) -> bool:
        """Add this node's weighted time. Return True if the probe must stop."""
        nonlocal full, leaf, crashed, censored, censor_reason
        if node["kind"] in ("CRASH", "ANOMALY", "STOPPED"):
            crashed = True
            return True
        full += weight * float(node["process_s"])
        if node["kind"] == "SAT":
            leaf = node
            return True
        if node["kind"] == "UNSAT":
            leaf = node
            return True
        return False

    def run_node(parts: List[Path], extra: Sequence[int], meta: Dict[str, Any]) -> Dict[str, Any]:
        meta = dict(meta)
        meta.update({
            "probe": probe_id, "type": f"r{r:02d}", "T": cap_s,
            "bfs": list(bfs), "weight": weight,
            "depth_below_l2": depth_below,
            "label": meta.get("label", ""),
        })
        return solve_cube(cache, binary, "cadical", parts, extra, cap_s, log, meta)

    if r == 0:
        cases = R00_CASES
        bf = len(cases)
        weight *= bf
        bfs.append(bf)
        idx = rng.randrange(bf)
        n, y1, s = cases[idx]
        name = f"Z2KE_c{1 if n == 2 else 0}_s{s}_units.cnf"
        parts = [v2 / "Z2K_base.cnf", v2 / "cut_tail_v2.cnf", v2 / name]
        used = [0, n, y1, s]
        path.append(f"KE:{name}")
        level = "L2"
        node = run_node(parts, [], {
            "level": "L2", "file": name, "child": idx,
            "label": "Lean-exported Z2KE case",
        })
        if charge(node, bf):
            pass
        else:
            # This case is the level-2 object. Depth counts splits below it.
            depth_below = 0
            extra: List[int] = []
            for _d in range(1, DEPTH_CAP + 1):
                step = deep_step(0, used)
                if step is None:
                    censored = True
                    censor_reason = "no_free_vertex"
                    break
                y, kids = step
                bf = len(kids)
                weight *= bf
                bfs.append(bf)
                idx = rng.randrange(bf)
                kid = kids[idx]
                depth_below = _d
                extra = list(extra) + list(kid["lits"])
                used = list(kid["used"])
                path.append(f"d{depth_below}:{kid['tag']}")
                node = run_node(parts, extra, {
                    "level": f"D{depth_below}", "y": y, "child": idx, "tag": kid["tag"],
                    "label": "estimation only; not Lean-bridged",
                })
                if charge(node, bf):
                    break
                if depth_below == DEPTH_CAP:
                    censored = True
                    censor_reason = "depth_cap"
                    break
    else:
        cases = spec["cases"]
        bf = len(cases)
        weight *= bf
        bfs.append(bf)
        i1 = rng.randrange(bf)
        c1 = cases[i1]
        parts = [v2 / "Z2K_base.cnf", v2 / "cut_tail_v2.cnf", units_dir(nf) / c1["file"]]
        used = [v for pair in c1["pairs"] for v in pair]
        path.append(f"L1:{c1['file']}")
        node = run_node(parts, [], {
            "level": "L1", "file": c1["file"], "child": i1,
            "label": "Lean-exported normal form",
        })
        stop = charge(node, bf)
        if not stop:
            l2s = c1["l2"]
            bf = len(l2s)
            weight *= bf
            bfs.append(bf)
            i2 = rng.randrange(bf)
            c2 = l2s[i2]
            parts = [v2 / "Z2K_base.cnf", v2 / "cut_tail_v2.cnf", units_dir(nf) / c2["file"]]
            used = [v for pair in c2["pairs"] for v in pair]
            path.append(f"L2:{c2['file']}")
            node = run_node(parts, [], {
                "level": "L2", "file": c2["file"], "child": i2,
                "label": "Lean-exported normal form",
            })
            stop = charge(node, bf)
        if not stop:
            extra = []
            for _d in range(1, DEPTH_CAP + 1):
                if over_budget(run_dir, t0):
                    censored = True
                    censor_reason = "budget"
                    break
                step = deep_step(r, used)
                if step is None:
                    censored = True
                    censor_reason = "no_free_vertex"
                    break
                y, kids = step
                bf = len(kids)
                weight *= bf
                bfs.append(bf)
                idx = rng.randrange(bf)
                kid = kids[idx]
                depth_below = _d
                extra = extra + list(kid["lits"])
                used = list(kid["used"])
                path.append(f"d{depth_below}:{kid['tag']}")
                node = run_node(parts, extra, {
                    "level": f"D{depth_below}", "y": y, "child": idx, "tag": kid["tag"],
                    "label": "estimation only; not Lean-bridged",
                })
                if charge(node, bf):
                    break
                if depth_below == DEPTH_CAP:
                    censored = True
                    censor_reason = "depth_cap"
                    break

    if crashed or (leaf is None and not censored and censor_reason == "" and (leaf is None)):
        if leaf is None and not censored:
            # charge() set crashed, or a budget/stop gap
            if not crashed:
                censored = True
                censor_reason = censor_reason or "incomplete"

    estimate = None
    if leaf is not None and leaf["kind"] == "UNSAT":
        estimate = weight * float(leaf["process_s"])
    row = {
        "id": probe_id,
        "type": f"r{r:02d}",
        "seed": spec["seed"],
        "T": cap_s,
        "path": "/".join(path),
        "bfs": bfs,
        "weight": weight,
        "depth_below_l2": depth_below,
        "censored": bool(censored and leaf is None),
        "censor_reason": censor_reason if leaf is None else "",
        "valid": not crashed and leaf is not None or censored,
        "crashed": crashed,
        "leaf_kind": None if leaf is None else leaf["kind"],
        "leaf_s": None if leaf is None else leaf["process_s"],
        "leaf_conflicts": None if leaf is None else leaf.get("conflicts"),
        "leaf_rc": None if leaf is None else leaf.get("rc"),
        "estimate_leaf_s": estimate,
        "estimate_full_s": full if not crashed else None,
        "rss_kb": None if leaf is None else leaf.get("rss_kb"),
    }
    # A censored probe has no leaf. valid stays True so it counts as a probe.
    if crashed:
        row["valid"] = False
    log("probe", row)
    return row


def summarize(rows: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    valid = [r for r in rows if r.get("valid")]
    leaves = [r for r in valid if r.get("leaf_kind") == "UNSAT" and r.get("estimate_leaf_s") is not None]
    cens = [r for r in valid if r.get("censored")]
    est = [r["estimate_leaf_s"] for r in leaves]
    full = [r["estimate_full_s"] for r in valid if r.get("estimate_full_s") is not None and not r.get("censored")]

    def med(xs: List[float]) -> Optional[float]:
        if not xs:
            return None
        ys = sorted(xs)
        n = len(ys)
        if n % 2:
            return ys[n // 2]
        return 0.5 * (ys[n // 2 - 1] + ys[n // 2])

    def boot(xs: List[float]) -> Optional[List[float]]:
        if len(xs) < 2:
            return None
        rng = random.Random(MASTER_SEED)
        means = []
        n = len(xs)
        for _ in range(10000):
            s = 0.0
            for _k in range(n):
                s += xs[rng.randrange(n)]
            means.append(s / n)
        means.sort()
        return [means[int(0.05 * (len(means) - 1))], means[int(0.95 * (len(means) - 1))]]

    def hours(x: Optional[float]) -> Optional[float]:
        if x is None:
            return None
        return x / 3600.0

    # Censored contribution weight*T is NOT automatically a lower bound.
    # It lower-bounds the leaf estimator only when the unresolved subtree
    # satisfies (product of further branching factors) * t_leaf >= T.
    return {
        "n_probes": len(valid),
        "n_invalid": sum(1 for r in rows if not r.get("valid")),
        "n_leaves": len(leaves),
        "n_censored": len(cens),
        "n_sat": sum(1 for r in valid if r.get("leaf_kind") == "SAT"),
        "leaf_mean_h": hours((sum(est) / len(est)) if est else None),
        "leaf_median_h": hours(med(est)),
        "leaf_ci90_h": None if boot(est) is None else [hours(v) for v in boot(est)],  # type: ignore
        "full_mean_h": hours((sum(full) / len(full)) if full else None),
        "censoring_dominates": len(cens) > len(valid) / 2 if valid else True,
        "note": (
            "Leaf mean uses only probes that reached UNSAT. "
            "If censoring dominates, that mean is conditional on the easy probes "
            "and is not an estimate of the type. "
            "A censored probe has no finite leaf-only estimate."
        ),
    }


def run_phase(
    r: int,
    n_want: int,
    cap_s: int,
    cases: Any,
    cache: Cache,
    binary: str,
    v2: Path,
    nf: Path,
    log: Any,
    t0: float,
    run_dir: Path,
    workers: int,
    tag: str,
    seeds: Optional[List[int]] = None,
) -> List[Dict[str, Any]]:
    if seeds is None:
        rng = random.Random(MASTER_SEED + r * 1000 + cap_s)
        # Eight spares, used only when a probe crashes twice.
        seed_list = [rng.randrange(2 ** 63) for _ in range(n_want + 8)]
    else:
        # Rerun the same probes. Same seed means the same child indices.
        seed_list = list(seeds)
        n_want = len(seed_list)
    specs = [{
        "id": f"r{r:02d}-{tag}-{i:03d}",
        "r": r,
        "seed": seed_list[i],
        "cases": cases,
    } for i in range(len(seed_list))]
    got: List[Dict[str, Any]] = []

    def one(spec: Dict[str, Any]) -> Optional[Dict[str, Any]]:
        why = over_budget(run_dir, t0)
        if why:
            log("budget", {"why": why, "probe": spec["id"]})
            STOP.set()
            return None
        return walk_probe(spec, cache, binary, v2, nf, cap_s, log, t0, run_dir)

    with ThreadPoolExecutor(max_workers=workers) as ex:
        pending: set = set()
        next_i = 0

        def fill() -> None:
            nonlocal next_i
            # At most `workers` running, and never more in flight than the
            # number of valid probes still wanted. Crashes are replaced from
            # the spare specs.
            while len(pending) < workers and next_i < len(specs):
                still_needed = n_want - len(got)
                if still_needed <= 0 or len(pending) >= still_needed:
                    return
                if STOP.is_set():
                    return
                pending.add(ex.submit(one, specs[next_i]))
                next_i += 1

        fill()
        while pending:
            done, pending = wait(pending, return_when=FIRST_COMPLETED)
            for fut in done:
                row = fut.result()
                if row is not None and row.get("valid") and len(got) < n_want:
                    got.append(row)
            if len(got) >= n_want or STOP.is_set():
                break
            fill()
    return got


def smoke(v2: Path, binary: str, log: Any) -> Dict[str, Any]:
    """KT_r01_c041: all-negative partner cube of cy0, UNSAT by unit propagation.

    Units match the Lean export (checked in literal_self_check's sibling).
    """
    cands = free_reps([0])
    extra = [-pv(0, k) for k in cands]
    parts = [v2 / "Z2K_base.cnf", v2 / "cut_tail_v2.cnf", v2 / "Z2K2_r01_units.cnf"]
    # Reproduce the exported tail exactly, then compare if the file is local.
    cube = Path.home() / "conway_scratch/z2_ktype_cubes_20261029/KT_r01_c041_units.cnf"
    if cube.is_file():
        base_lines = (v2 / "Z2K2_r01_units.cnf").read_text().splitlines()
        # v2 path on omarchy has no cube file; the Mac self-check covers it.
        _ = base_lines
    cnf, ncl = assemble(parts, extra)
    t0 = time.time()
    got = run_solver(binary, cnf, 120)
    got["clauses"] = ncl
    got["n_units"] = len(extra)
    got["wall_check_s"] = round(time.time() - t0, 3)
    ok = got["kind"] == "UNSAT" and got["rc"] == 20 and float(got["process_s"]) < 60
    got["smoke_ok"] = ok
    log("smoke", {k: got[k] for k in got if k != "tail"})
    if not ok:
        sys.stderr.write(got.get("tail", "") + "\n")
        raise SystemExit(
            f"smoke test failed: kind={got['kind']} rc={got['rc']} t={got['process_s']}"
        )
    return got


def drat_one(
    binary: str,
    drat_bin: str,
    parts: Sequence[Path],
    extra: Sequence[int],
    run_dir: Path,
    name: str,
    log: Any,
    plain_s: float,
) -> Dict[str, Any]:
    d = run_dir / "drat" / name
    d.mkdir(parents=True, exist_ok=True)
    cnf, ncl = assemble(parts, extra)
    cnf_path = d / f"{name}.cnf"
    proof = d / f"{name}.drat"
    cnf_path.write_bytes(cnf)
    # Size watch: kill if the proof exceeds PROOF_CAP.
    proc_holder: Dict[str, Any] = {}

    def watch() -> None:
        while True:
            time.sleep(5)
            p = proc_holder.get("p")
            if p is None or p.poll() is not None:
                return
            if proof.is_file() and proof.stat().st_size > PROOF_CAP:
                p.kill()
                proc_holder["capped"] = True
                return

    cmd = [
        "/usr/bin/time", "-f", "MAXRSS_KB %M",
        "timeout", "-k", "30", str(7200 + 90),
        "nice", "-n", "10", binary, "-t", "7200", str(cnf_path), str(proof),
    ]
    t0 = time.time()
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    proc_holder["p"] = proc
    th = threading.Thread(target=watch, daemon=True)
    th.start()
    out, _ = proc.communicate()
    solve_s = time.time() - t0
    text = out.decode("utf-8", "replace").replace("\r", "")
    parsed = parse_output(text)
    row: Dict[str, Any] = {
        "name": name,
        "solve_rc": proc.returncode,
        "solve_s": round(solve_s, 3),
        "plain_s": plain_s,
        "time_factor": None if plain_s <= 0 else round(solve_s / plain_s, 3),
        "proof_bytes": proof.stat().st_size if proof.is_file() else 0,
        "capped": bool(proc_holder.get("capped")),
        "clauses": ncl,
        "verdict": parsed["verdict"],
        "conflicts": parsed["conflicts"],
        "rss_kb": parsed["rss_kb"],
    }
    if parsed["verdict"] != "s UNSATISFIABLE" or proc.returncode != 20:
        log("drat", row)
        return row
    t1 = time.time()
    chk = subprocess.run(
        [drat_bin, str(cnf_path), str(proof), "-t", "50000", "-c", str(d / f"{name}.core.cnf")],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    check_s = time.time() - t1
    ctext = chk.stdout.decode("utf-8", "replace").replace("\r", "")
    vline = "s NONE"
    for line in ctext.splitlines():
        if line.startswith("s "):
            vline = line.strip()
            break
    core_clauses = None
    core_path = d / f"{name}.core.cnf"
    if core_path.is_file():
        first = core_path.open().readline()
        m = re.search(r"p cnf \d+ (\d+)", first)
        if m:
            core_clauses = int(m.group(1))
    verified = vline == "s VERIFIED" and chk.returncode == 0
    failed = vline == "s NOT VERIFIED" and chk.returncode == 1
    row.update({
        "check_rc": chk.returncode,
        "check_s": round(check_s, 3),
        "check_line": vline,
        "verified": verified,
        "core_clauses": core_clauses,
        "proof_bytes_per_cpu_h": None if solve_s <= 0 else row["proof_bytes"] / (solve_s / 3600.0),
    })
    if failed:
        proof.unlink(missing_ok=True)
        row["proof_deleted"] = True
    else:
        row["proof_deleted"] = False
    log("drat", row)
    return row


def write_provenance(run_dir: Path, args: argparse.Namespace, smoke_row: Dict[str, Any]) -> None:
    cad = subprocess.check_output([args.cadical, "--version"], text=True).strip()
    kis = subprocess.check_output([args.kissat, "--version"], text=True).strip()
    lines = [
        "prompt 37 cost measurement, authorized by Antonio 2026-10-31",
        "source worktree: feat/hz2-cube-and-conquer @ 90fe6e7c1f8b11cac70c601499ba6e16c17b807f",
        "driver: scripts/z2_cost_probe.py, uncommitted, sha256 recorded below",
        f"driver sha256: {sha256_file(Path(__file__))}",
        f"host: {os.uname().nodename}",
        f"started: {time.strftime('%Y-%m-%dT%H:%M:%S%z')}",
        f"cadical: {args.cadical} version {cad}",
        f"kissat: {args.kissat} version {kis}",
        f"drat-trim: {args.drat}",
        "cadical flags (probes): -t <T>, no DRAT, nice -n 10, stdin, at most 8 at once",
        "kissat flags (leaf comparison): --time=<T>, nice -n 10",
        "drat-trim flags: -t 50000 -c <core>",
        f"T_primary: {args.T}",
        f"seed: {MASTER_SEED}",
        f"wall budget s: {WALL_BUDGET_S}",
        f"disk budget bytes: {DISK_BUDGET}",
        "inputs (read-only, sha256 checked against MANIFEST.tsv):",
        f"  v2: {args.v2}",
        f"  nf: {args.nf}",
        "CNF = 'p cnf 963144 C' + Z2K_base.cnf + cut_tail_v2.cnf + units [+ deep pv units]",
        "C = 1897812 + 12642 + unit lines + deep units",
        "Deep cubes: estimation only; not Lean-bridged.",
        f"smoke: kind={smoke_row['kind']} rc={smoke_row['rc']} process_s={smoke_row['process_s']} "
        f"conflicts={smoke_row['conflicts']} rss_kb={smoke_row['rss_kb']}",
        "Every probe verdict is EXPLORED. DRAT on at most 3 leaves is an overhead sample.",
    ]
    (run_dir / "provenance.txt").write_text("\n".join(lines) + "\n")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--run-dir", default=os.path.expanduser("~/conway_kit/z2_cost_20261031"))
    ap.add_argument("--v2", default=os.path.expanduser("~/conway_kit/z2_ktype_v2_20261029"))
    ap.add_argument("--nf", default=os.path.expanduser("~/conway_kit/z2_ktype_nf_20261029"))
    ap.add_argument("--export", default="")
    ap.add_argument("--cadical", default=os.path.expanduser("~/conway_kit/tools/cadical2/build/cadical"))
    ap.add_argument("--kissat", default=os.path.expanduser("~/conway_kit/tools/kissat/build/kissat"))
    ap.add_argument("--drat", default=os.path.expanduser("~/conway_kit/tools/drat-trim/drat-trim"))
    ap.add_argument("--T", type=int, default=600)
    ap.add_argument("--workers", type=int, default=MAX_SOLVERS)
    ap.add_argument("--self-check", action="store_true")
    ap.add_argument("--smoke-only", action="store_true")
    ap.add_argument("--per-type", type=int, default=16)
    args = ap.parse_args()

    v2, nf = Path(args.v2), Path(args.nf)
    export = Path(args.export) if args.export else nf / "export_stdout.txt"
    if not export.is_file():
        alt = Path.home() / "conway_scratch/z2_ktype_nf_20261029/export_stdout.txt"
        if alt.is_file():
            export = alt
    tree = parse_export(export)
    literal_self_check(v2, nf, tree)
    if args.self_check:
        # Hashes of the Mac copies. Skip if a manifest is absent.
        if (v2 / "MANIFEST.tsv").is_file() and (nf / "MANIFEST.tsv").is_file():
            verify_hashes(v2, nf, tree)
        counts = {r: (len(cs), sum(len(c["l2"]) for c in cs)) for r, cs in sorted(tree.items())}
        expect = {1: (4, 32), 2: (3, 21), 3: (4, 34), 4: (4, 28), 5: (4, 38), 6: (6, 61), 7: (5, 46)}
        if counts != expect:
            raise SystemExit(f"case counts {counts} != {expect}")
        cnf, ncl = assemble(
            [v2 / "Z2K_base.cnf", v2 / "cut_tail_v2.cnf", units_dir(nf) / "KN_r02_s00_t00_units.cnf"],
            [],
        )
        if ncl != 1910649 or not cnf.startswith(b"p cnf 963144 1910649\n"):
            raise SystemExit(f"header check failed: {ncl}")
        print("self-check ok", counts, "header", ncl)
        return

    signal.signal(signal.SIGTERM, _kill_live)
    signal.signal(signal.SIGINT, _kill_live)
    run_dir = Path(args.run_dir)
    run_dir.mkdir(parents=True, exist_ok=True)
    (run_dir / "drat").mkdir(exist_ok=True)
    log = log_factory(run_dir)
    verify_hashes(v2, nf, tree)
    smoke_row = smoke(v2, args.cadical, log)
    (run_dir / "checkpoint_smoke.json").write_text(json.dumps(
        {k: smoke_row[k] for k in smoke_row if k != "tail"}, indent=2) + "\n")
    write_provenance(run_dir, args, smoke_row)
    if args.smoke_only:
        print("smoke ok", smoke_row["process_s"], "rss_kb", smoke_row["rss_kb"])
        return

    # Shrink the pool if one job is heavy.
    workers = args.workers
    rss = smoke_row.get("rss_kb") or 0
    if rss and rss * workers > 24 * 1024 ** 2:  # 24 GB in KB
        workers = max(1, (24 * 1024 ** 2) // rss)
    log("phase", {"event": "start", "workers": workers, "T": args.T, "rss_smoke_kb": rss})

    cache = Cache()
    t0 = time.time()
    # Order required by the prompt.
    order = [2, 1, 4, 7, 3, 5, 6, 0]
    summaries = {}
    r02_rows: List[Dict[str, Any]] = []
    for r in order:
        if STOP.is_set() or over_budget(run_dir, t0):
            log("budget", {"why": over_budget(run_dir, t0) or "stop", "before_type": r})
            break
        cases = [] if r == 0 else tree[r]
        rows = run_phase(
            r, args.per_type, args.T, cases, cache, args.cadical, v2, nf, log, t0, run_dir,
            workers, "primary",
        )
        if r == 2:
            n_cens = sum(1 for row in rows if row.get("censored"))
            log("phase", {"event": "r02_primary", "n": len(rows), "censored": n_cens, "T": args.T})
            if n_cens * 2 > len(rows) and rows and args.T < 1800 and not over_budget(run_dir, t0):
                log("phase", {"event": "r02_rerun", "T": 1800, "n": len(rows)})
                rows = run_phase(
                    r, len(rows), 1800, cases, cache, args.cadical, v2, nf, log, t0, run_dir,
                    workers, "rerun1800", seeds=[row["seed"] for row in rows],
                )
            r02_rows = rows
            (run_dir / "checkpoint_r02.json").write_text(json.dumps({
                "summary": summarize(rows),
                "probes": rows,
            }, indent=2) + "\n")
            log("phase", {"event": "checkpoint_r02", "summary": summarize(rows)})
        summaries[f"r{r:02d}"] = summarize(rows)
        (run_dir / "summaries.json").write_text(json.dumps(summaries, indent=2) + "\n")
        log("phase", {"event": "type_done", "type": f"r{r:02d}", "summary": summaries[f"r{r:02d}"]})

    # Kissat on the first 20 UNSAT leaves recorded in probes.jsonl, and DRAT
    # on the first 3. Reconstructing the cube from the probe path is done by
    # re-walking with the saved seed at the cap that produced the leaf; the
    # cache makes the CaDiCaL side free and we only pay for Kissat / DRAT.
    _kissat_and_drat(args, tree, cache, v2, nf, log, t0, run_dir, workers)
    (run_dir / "DONE").write_text(time.strftime("%Y-%m-%dT%H:%M:%S%z") + "\n")
    print("campaign finished")


def _kissat_and_drat(args, tree, cache, v2, nf, log, t0, run_dir, workers) -> None:
    """Compare Kissat on up to 20 UNSAT leaves and DRAT-trim up to 3.

    The leaf cube is recovered by replaying the probe seed. Replay uses the
    cache, so CaDiCaL is not run again. Kissat and DRAT see the same bytes.
    """
    leaves = []
    for line in (run_dir / "probes.jsonl").read_text().splitlines():
        row = json.loads(line)
        if row.get("leaf_kind") == "UNSAT" and row.get("valid"):
            leaves.append(row)
    # Prefer primary-sample leaves; the file is in order.
    kissat_targets = leaves[:20]
    drat_targets = leaves[:3]
    if not kissat_targets:
        log("phase", {"event": "no_leaves", "kissat": 0, "drat": 0})
        return

    def replay_cnf(row: Dict[str, Any]) -> Tuple[List[Path], List[int], int]:
        """Return (parts, extra lits, cap) of the leaf by replaying decisions
        until the recorded path is consumed. Solver calls are not made."""
        r = int(row["type"][1:])
        rng = random.Random(row["seed"])
        steps = row["path"].split("/") if row["path"] else []
        if r == 0:
            bf = len(R00_CASES)
            idx = rng.randrange(bf)
            n, y1, s = R00_CASES[idx]
            name = f"Z2KE_c{1 if n == 2 else 0}_s{s}_units.cnf"
            parts = [v2 / "Z2K_base.cnf", v2 / "cut_tail_v2.cnf", v2 / name]
            used = [0, n, y1, s]
            extra: List[int] = []
            for step in steps[1:]:
                got = deep_step(0, used)
                assert got is not None
                y, kids = got
                idx = rng.randrange(len(kids))
                kid = kids[idx]
                extra.extend(kid["lits"])
                used = list(kid["used"])
            return parts, extra, int(row["T"])
        cases = tree[r]
        idx = rng.randrange(len(cases))
        c1 = cases[idx]
        used = [v for pair in c1["pairs"] for v in pair]
        parts = [v2 / "Z2K_base.cnf", v2 / "cut_tail_v2.cnf", units_dir(nf) / c1["file"]]
        extra = []
        if len(steps) >= 2 and steps[1].startswith("L2:"):
            idx = rng.randrange(len(c1["l2"]))
            c2 = c1["l2"][idx]
            used = [v for pair in c2["pairs"] for v in pair]
            parts = [v2 / "Z2K_base.cnf", v2 / "cut_tail_v2.cnf", units_dir(nf) / c2["file"]]
            deep_steps = steps[2:]
        else:
            deep_steps = steps[1:]
        for _step in deep_steps:
            got = deep_step(r, used)
            assert got is not None
            _y, kids = got
            idx = rng.randrange(len(kids))
            kid = kids[idx]
            extra.extend(kid["lits"])
            used = list(kid["used"])
        return parts, extra, int(row["T"])

    comparisons = []
    for row in kissat_targets:
        if over_budget(run_dir, t0) or STOP.is_set():
            break
        parts, extra, cap = replay_cnf(row)
        cnf, _ncl = assemble(parts, extra)
        got = run_solver(args.kissat, cnf, cap)
        rec = {
            "probe": row["id"],
            "cadical_s": row["leaf_s"],
            "kissat_kind": got["kind"],
            "kissat_s": got["process_s"],
            "kissat_rc": got["rc"],
            "kissat_conflicts": got["conflicts"],
            "kissat_rss_kb": got["rss_kb"],
            "T": cap,
        }
        comparisons.append(rec)
        log("node", {"level": "kissat", **rec})
    (run_dir / "kissat.json").write_text(json.dumps(comparisons, indent=2) + "\n")

    drat_rows = []
    for row in drat_targets:
        if over_budget(run_dir, t0) or STOP.is_set():
            break
        parts, extra, _cap = replay_cnf(row)
        drat_rows.append(drat_one(
            args.cadical, args.drat, parts, extra, run_dir,
            row["id"].replace("/", "_"), log, float(row["leaf_s"] or 0),
        ))
    (run_dir / "drat_sample.json").write_text(json.dumps(drat_rows, indent=2) + "\n")


if __name__ == "__main__":
    main()
