#!/usr/bin/env python3
"""Positive controls by two methods: cache extraction and recomputation from graph edge lists.

Spec: h2_controls (H2, coder)
Target:
(1) Show that H1's CNF accepts the true Phi at every control line, by two independent extractions of Phi.
(2) Method 1 reads from q0_ctl.pkl cache. Method 2 recomputes from data/controls/*.edges.
(3) Wait until scratch/hz2_p43/helper_out/h1_cnf.out.md exists before running CNF builds.
(4) Evaluate clauses in Python under aux_assignment, count violated clauses.
(5) Run Kissat on CNF + units (deduplicated by sha256), asserting exit code 10 (SAT).
(6) Output: JSONL in ~/conway_scratch/c3b_20261104/h2_controls/controls.jsonl.
"""
import argparse
import hashlib
import json
import os
import pickle
import subprocess
import sys
import time
from collections import Counter, defaultdict
from typing import Any, Dict, List, Optional, Set, Tuple

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
WORKTREE = os.path.abspath(os.path.join(HERE, "../.."))
sys.path.insert(0, os.path.join(WORKTREE, "scripts"))
sys.path.insert(0, os.path.join(WORKTREE, "scripts", "z2_c3b"))

import z2_nontwin_controls as nc  # noqa: E402
import c3b_cnf  # noqa: E402

CTL_PKL = os.path.expanduser("~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl")
DATA_CONTROLS = os.path.join(WORKTREE, "data", "controls")
H1_OUT = os.path.join(WORKTREE, "scratch", "hz2_p43", "helper_out", "h1_cnf.out.md")
OUT_JSONL_DEFAULT = os.path.expanduser("~/conway_scratch/c3b_20261104/h2_controls/controls.jsonl")

STEMS = {
    "BvLS": "bvls243",
    "Gamma'": "twin243",
    "Gamma3": "gamma3_aut864",
    "Gamma4": "gamma4_aut3888",
}


def get_canonical_W(n: int = 20) -> Tuple[List[Tuple[int, int]], Dict[Tuple[int, int], int]]:
    W = [(i, j) for i in range(n) for j in range(i + 1, n) if j != i ^ 1]
    W_map = {pair: idx for idx, pair in enumerate(W)}
    return W, W_map


def extract_method1(c: Dict[str, Any], e: int) -> Dict[str, Any]:
    """Method 1: Extract Phi, mu, nu from cache."""
    m = c["m"]
    assert m == 11
    p = 2 * e
    P = [x for x in range(2 * m) if x // 2 != e]
    pos = {x: i for i, x in enumerate(P)}
    NE = c["NE"]
    W_ctl = [v for v, (x, y) in enumerate(NE) if x // 2 != e and y // 2 != e]
    assert len(W_ctl) == 180

    mu = [pos[c["mu"][p][P[i]]] for i in range(20)]
    nu = [pos[c["nu"][p][P[i]]] for i in range(20)]

    W_canon, W_map = get_canonical_W(20)
    pages = [[] for _ in range(20)]
    for v in W_ctl:
        x, y = NE[v]
        w = W_map[(pos[x], pos[y])]
        for pt in c["phi"][p][v]:
            pages[pos[pt]].append(w)

    for x in range(20):
        pages[x].sort()

    digest = hashlib.sha256(repr((mu, nu, pages)).encode("ascii")).hexdigest()
    return {"mu": mu, "nu": nu, "pages": pages, "digest": digest}


def extract_method2(adj: Any, c: Dict[str, Any], e: int, precomputed_X: Optional[Tuple[Any, Any, Any]] = None) -> Dict[str, Any]:
    """Method 2: Recompute Phi, mu, nu from graph edge list."""
    a = c["a"]
    m = c["m"]
    assert m == 11
    p = 2 * e
    P = [x for x in range(2 * m) if x // 2 != e]
    pos = {x: i for i, x in enumerate(P)}

    if precomputed_X is not None:
        NE, idx, X = precomputed_X
    else:
        L = nc.Local(adj, a)
        NE = [(x, y) for x in range(22) for y in range(22) if x < y and x // 2 != y // 2]
        idx = {pq: i for i, pq in enumerate(NE)}
        fv = [L.f(x, y) for (x, y) in NE]
        X = [[int(fv[z] in adj[fv[y]]) for z in range(len(NE))] for y in range(len(NE))]

    F = lambda p_pt, u_pt: idx[tuple(sorted((p_pt, u_pt)))]
    Np = [x for x in range(22) if x // 2 != p // 2]
    mu_raw = {}
    nu_raw = {}
    for u in Np:
        a_cand = [v for v in Np if v != u and X[F(p, u)][F(p, v)]]
        b_cand = [w for w in Np if X[F(p, u)][F(p ^ 1, w)]]
        mu_raw[u] = a_cand[0]
        nu_raw[u] = b_cand[0] ^ 1

    mu = [pos[mu_raw[P[i]]] for i in range(20)]
    nu = [pos[nu_raw[P[i]]] for i in range(20)]

    W_ctl = [v for v, (x, y) in enumerate(NE) if x // 2 != e and y // 2 != e]
    assert len(W_ctl) == 180
    W_canon, W_map = get_canonical_W(20)
    pages = [[] for _ in range(20)]
    for v in W_ctl:
        x, y = NE[v]
        w = W_map[(pos[x], pos[y])]
        phi_pts = [pt for pt in P if X[idx[tuple(sorted((p, pt)))]][v]]
        for pt in phi_pts:
            pages[pos[pt]].append(w)

    for x in range(20):
        pages[x].sort()

    digest = hashlib.sha256(repr((mu, nu, pages)).encode("ascii")).hexdigest()
    return {"mu": mu, "nu": nu, "pages": pages, "digest": digest}


def wait_for_h1(max_hours: float = 4.0, poll_interval: int = 60) -> bool:
    """Waits until scratch/hz2_p43/helper_out/h1_cnf.out.md exists."""
    t0 = time.time()
    max_secs = max_hours * 3600
    while not os.path.exists(H1_OUT):
        elapsed = time.time() - t0
        if elapsed >= max_secs:
            print(f"Timed out after {elapsed:.0f}s waiting for {H1_OUT}", file=sys.stderr)
            return False
        print(f"Waiting for {H1_OUT} ... ({elapsed:.0f}s elapsed, polling every {poll_interval}s)", flush=True)
        time.sleep(poll_interval)
    print(f"Found {H1_OUT} after {time.time() - t0:.1f}s", flush=True)
    return True


def check_disk_space() -> int:
    """Returns available GiB on /."""
    try:
        res = subprocess.run(["df", "-g", "/"], capture_output=True, text=True, check=True)
        lines = res.stdout.strip().splitlines()
        if len(lines) >= 2:
            parts = lines[1].split()
            # On macOS df -g output: Filesystem 1G-blocks Used Available ...
            return int(parts[3])
    except Exception:
        pass
    return 10  # fallback


def fast_count_violations(clauses: List[List[int]], assign: List[bool]) -> int:
    """Fast check of clause satisfaction under assign."""
    bad = 0
    for cl in clauses:
        sat = False
        for lit in cl:
            if lit > 0:
                if assign[lit]:
                    sat = True
                    break
            else:
                if not assign[-lit]:
                    sat = True
                    break
        if not sat:
            bad += 1
    return bad


class CNFAppenderSolver:
    def __init__(self, kissat_bin: str = "/opt/homebrew/bin/kissat"):
        self.kissat_bin = kissat_bin
        self.tmp_path = f"/tmp/c3b_base_{os.getpid()}_{time.time_ns()}.cnf"
        self.current_key: Optional[Tuple[Tuple[int, ...], Tuple[int, ...]]] = None
        self.base_file_size = 0
        self.nvars = 0
        self.nclauses = 0

    def cleanup(self):
        if os.path.exists(self.tmp_path):
            try:
                os.remove(self.tmp_path)
            except Exception:
                pass

    def prepare_base(self, mu: List[int], nu: List[int], clauses: List[List[int]], nvars: int):
        key = (tuple(mu), tuple(nu))
        if self.current_key == key and os.path.exists(self.tmp_path):
            return

        self.current_key = key
        self.nvars = nvars
        self.nclauses = len(clauses)

        with open(self.tmp_path, "wb", buffering=1048576) as f:
            hdr = f"p cnf {nvars:10d} {len(clauses):10d}\n".encode("ascii")
            f.write(hdr)
            buf = []
            for cl in clauses:
                buf.append(" ".join(map(str, cl)) + " 0\n")
                if len(buf) >= 50000:
                    f.write("".join(buf).encode("ascii"))
                    buf.clear()
            if buf:
                f.write("".join(buf).encode("ascii"))
                buf.clear()
        self.base_file_size = os.path.getsize(self.tmp_path)

    def solve(self, pages: List[List[int]], tlim: int = 120) -> Tuple[str, str, float]:
        page_units = []
        for x in range(20):
            page_set = set(pages[x])
            for w in range(180):
                var = 1 + x * 180 + w
                page_units.append(var if w in page_set else -var)

        total_clauses = self.nclauses + len(page_units)
        mod_hdr = f"p cnf {self.nvars:10d} {total_clauses:10d}\n".encode("ascii")
        orig_hdr = f"p cnf {self.nvars:10d} {self.nclauses:10d}\n".encode("ascii")

        units_bytes = "".join(f"{u} 0\n" for u in page_units).encode("ascii")

        with open(self.tmp_path, "r+b") as f:
            f.seek(0)
            f.write(mod_hdr)
            f.seek(self.base_file_size)
            f.write(units_bytes)
            f.flush()

            f.seek(0)
            h = hashlib.sha256()
            while chunk := f.read(1048576):
                h.update(chunk)
            full_sha = h.hexdigest()

        t0 = time.time()
        res = subprocess.run(
            ["nice", "-n", "10", self.kissat_bin, f"--time={tlim}", self.tmp_path],
            capture_output=True,
            text=True,
        )
        dt = time.time() - t0

        with open(self.tmp_path, "r+b") as f:
            f.seek(self.base_file_size)
            f.truncate()
            f.seek(0)
            f.write(orig_hdr)
            f.flush()

        verdict = "SAT" if res.returncode == 10 else ("UNSAT" if res.returncode == 20 else f"TIMEOUT/CODE_{res.returncode}")
        return verdict, full_sha, dt


def main():
    parser = argparse.ArgumentParser(description="Run positive controls by two methods")
    parser.add_argument("--cache", type=str, default=CTL_PKL, help="Path to q0_ctl.pkl")
    parser.add_argument("--out", type=str, default=OUT_JSONL_DEFAULT, help="Path to output controls.jsonl")
    parser.add_argument("--family", type=str, default=None, help="Filter to specific family (e.g. Gamma3, BvLS)")
    parser.add_argument("--start-rec", type=int, default=0, help="Start record index in cache")
    parser.add_argument("--count-rec", type=int, default=999999, help="Number of records to process")
    parser.add_argument("--skip-wait", action="store_true", help="Skip waiting for h1_cnf.out.md")
    args = parser.parse_args()

    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)

    if not args.skip_wait:
        ok = wait_for_h1(max_hours=4.0, poll_interval=30)
        if not ok:
            sys.exit(1)

    print(f"Loading cache: {args.cache} ...", flush=True)
    with open(args.cache, "rb") as f:
        C = pickle.load(f)

    # Load control graph adjacencies for Method 2
    print("Loading control graph edge lists ...", flush=True)
    graphs_adj = {}
    for gname, stem in STEMS.items():
        adj, _ = nc.load_graph(DATA_CONTROLS, stem)
        graphs_adj[gname] = [set(nb) for nb in adj]

    # Load existing JSONL to resume
    existing_keys: Set[Tuple[int, int, int]] = set()
    eval_cache: Dict[str, Tuple[int, str]] = {}
    summary_tally: Dict[Tuple[str, int], Counter] = defaultdict(Counter)

    if os.path.exists(args.out):
        print(f"Reading existing results from {args.out} ...", flush=True)
        with open(args.out, "r") as f:
            for line in f:
                if not line.strip():
                    continue
                try:
                    r = json.loads(line)
                    k = (r["record"], r["line"], r["method"])
                    existing_keys.add(k)
                    fam = r["family"]
                    meth = r["method"]
                    v_clauses = r["violated_clauses"]
                    k_verd = r["kissat_verdict"]
                    d = r["digest"]
                    eval_cache[d] = (v_clauses, k_verd)
                    summary_tally[(fam, meth)]["tested"] += 1
                    if v_clauses > 0:
                        summary_tally[(fam, meth)]["failures"] += 1
                    if k_verd == "SAT":
                        summary_tally[(fam, meth)]["sat"] += 1
                    else:
                        summary_tally[(fam, meth)]["other"] += 1
                except Exception:
                    pass

    print(f"Resuming: {len(existing_keys)} (record, line, method) entries already present.", flush=True)

    appender = CNFAppenderSolver()
    out_file = open(args.out, "a")

    total_disagreements = 0
    lines_tested_pair = 0
    t0_all = time.time()

    records_to_process = []
    for ci, c in enumerate(C):
        g, m = c["graph"], c["m"]
        if m != 11:
            continue
        if args.family and g != args.family:
            continue
        if ci < args.start_rec or ci >= args.start_rec + args.count_rec:
            continue
        records_to_process.append((ci, c))

    print(f"Records to process: {len(records_to_process)} records ({len(records_to_process) * 11} lines)", flush=True)

    example_saved_families: Set[str] = set()
    h2_controls_dir = os.path.dirname(os.path.abspath(args.out))

    lines_count_since_disk_check = 0
    try:
        for step_i, (ci, c) in enumerate(records_to_process):
            g = c["graph"]
            adj = graphs_adj[g]

            # Precompute X data for Method 2 once per record
            L = nc.Local(adj, c["a"])
            NE = [(x, y) for x in range(22) for y in range(22) if x < y and x // 2 != y // 2]
            idx = {pq: i for i, pq in enumerate(NE)}
            fv = [L.f(x, y) for (x, y) in NE]
            X = [[int(fv[z] in adj[fv[y]]) for z in range(len(NE))] for y in range(len(NE))]
            precomputed_X = (NE, idx, X)

            for e in range(11):
                lines_count_since_disk_check += 1
                if lines_count_since_disk_check >= 100:
                    lines_count_since_disk_check = 0
                    free_gib = check_disk_space()
                    if free_gib < 7:
                        print(f"Low disk space: {free_gib} GiB free (< 7 GiB). Pausing for 30s ...", file=sys.stderr)
                        time.sleep(30)

                key1 = (ci, e, 1)
                key2 = (ci, e, 2)
                done1 = key1 in existing_keys
                done2 = key2 in existing_keys

                if done1 and done2:
                    continue

                # Method 1
                m1 = extract_method1(c, e)
                # Method 2
                m2 = extract_method2(adj, c, e, precomputed_X=precomputed_X)

                # Compare methods line by line
                lines_tested_pair += 1
                if m1["digest"] != m2["digest"]:
                    total_disagreements += 1
                    print(f"DISAGREEMENT at record {ci} ({g}) line {e}: m1_digest={m1['digest']} vs m2_digest={m2['digest']}", file=sys.stderr)

                # Process Method 1 and Method 2
                for meth_id, m_data in ((1, m1), (2, m2)):
                    if (ci, e, meth_id) in existing_keys:
                        continue

                    mu = m_data["mu"]
                    nu = m_data["nu"]
                    pages = m_data["pages"]
                    digest = m_data["digest"]

                    if digest in eval_cache:
                        violated_clauses, kissat_verdict = eval_cache[digest]
                    else:
                        # (i) Build CNF
                        nvars, clauses, segments = c3b_cnf.build(11, mu, nu)

                        # Save one example CNF per family as instructed by coordinator
                        if g not in example_saved_families:
                            example_path = os.path.join(h2_controls_dir, f"{g}_example.cnf")
                            with open(example_path, "w", encoding="ascii") as ef:
                                ef.write(f"p cnf {nvars} {len(clauses)}\n")
                                for cl in clauses:
                                    ef.write(" ".join(map(str, cl)) + " 0\n")
                            example_saved_families.add(g)
                            print(f"Saved example CNF for family {g}: {example_path} ({len(clauses)} clauses)")

                        # (ii) Evaluate every clause under aux_assignment
                        assign = c3b_cnf.aux_assignment(11, mu, nu, pages)
                        violated_clauses = fast_count_violations(clauses, assign)

                        # (iii) Kissat on CNF + units (deduplicated by digest/sha256)
                        appender.prepare_base(mu, nu, clauses, nvars)
                        kissat_verdict, full_sha, dt_kissat = appender.solve(pages)
                        eval_cache[digest] = (violated_clauses, kissat_verdict)

                    row = {
                        "family": g,
                        "record": ci,
                        "line": e,
                        "method": meth_id,
                        "violated_clauses": violated_clauses,
                        "kissat_verdict": kissat_verdict,
                        "digest": digest,
                    }
                    out_file.write(json.dumps(row) + "\n")
                    out_file.flush()
                    existing_keys.add((ci, e, meth_id))

                    summary_tally[(g, meth_id)]["tested"] += 1
                    if violated_clauses > 0:
                        summary_tally[(g, meth_id)]["failures"] += 1
                    if kissat_verdict == "SAT":
                        summary_tally[(g, meth_id)]["sat"] += 1
                    else:
                        summary_tally[(g, meth_id)]["other"] += 1

            if (step_i + 1) % 10 == 0 or (step_i + 1) == len(records_to_process):
                print(f"Processed {step_i + 1}/{len(records_to_process)} records ({time.time() - t0_all:.1f}s)", flush=True)
    finally:
        out_file.close()
        appender.cleanup()

    print("\n================ CONTROLS SUMMARY ================")
    print(f"Total lines checked for method agreement: {lines_tested_pair}")
    print(f"Number of lines where two methods disagree: {total_disagreements}")
    print("\nTable per family and method:")
    print(f"{'Family':<10} {'Method':<8} {'Tested':<8} {'Clause Failures':<16} {'Kissat SAT':<12} {'Kissat Other':<12}")
    print("-" * 70)
    for (fam, meth), counts in sorted(summary_tally.items()):
        print(f"{fam:<10} M{meth:<7} {counts['tested']:<8} {counts['failures']:<16} {counts['sat']:<12} {counts['other']:<12}")

    summary_file = os.path.join(h2_controls_dir, "controls_summary.json")
    summary_data = {
        "lines_tested_pair": lines_tested_pair,
        "total_disagreements": total_disagreements,
        "table": {f"{fam}_M{meth}": dict(counts) for (fam, meth), counts in summary_tally.items()},
    }
    with open(summary_file, "w") as sf:
        json.dump(summary_data, sf, indent=2)
    print(f"Summary saved to {summary_file}")


if __name__ == "__main__":
    main()
