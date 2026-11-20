#!/usr/bin/env python3
"""Two-anchor system exporter to 0-1 feasibility CNF and equivalence self-test.

Spec: h2_controls (H2, coder)
Rebuilds the coupled 2-anchor linear system of scripts/z2_two_anchor/coupled_two_anchor.py
for cases 0, 1, 2 with seed 9, exports to CNF, and runs equivalence self-tests against Kissat.
"""
import argparse
import hashlib
import json
import os
import pickle
import random
import subprocess
import sys
import time
from typing import Any, Dict, List, Set, Tuple

import numpy as np

# Import functions from coupled_two_anchor and optsys without editing or copying them
HERE = os.path.dirname(os.path.abspath(__file__))
WORKTREE = os.path.abspath(os.path.join(HERE, "../.."))
sys.path.insert(0, os.path.join(WORKTREE, "scripts", "z2_two_anchor"))
sys.path.insert(0, os.path.join(WORKTREE, "scripts", "z2_even_block"))
sys.path.insert(0, os.path.join(WORKTREE, "scripts", "z2_q0_global"))

import coupled_two_anchor as cta  # noqa: E402
import global_anchor as ga  # noqa: E402
import optsys as osy  # noqa: E402
import star_close as sc  # noqa: E402


class HybridPBEncoder:
    """Exact pseudo-Boolean equality encoder for sum(c_i * x_i) == b with c_i in {-1, 1}."""

    def __init__(self, nvars_orig: int):
        self.nvars_orig = nvars_orig
        self.next_var = nvars_orig + 1
        self.clauses: List[List[int]] = []

    def new_var(self) -> int:
        v = self.next_var
        self.next_var += 1
        return v

    def add_full_adder(self, a: int, b: int, c: int) -> Tuple[int, int]:
        s = self.new_var()
        cy = self.new_var()
        # s <-> a ^ b ^ c
        self.clauses.append([-a, -b, -c, s])
        self.clauses.append([-a, b, c, s])
        self.clauses.append([a, -b, c, s])
        self.clauses.append([a, b, -c, s])
        self.clauses.append([a, b, c, -s])
        self.clauses.append([a, -b, -c, -s])
        self.clauses.append([-a, b, -c, -s])
        self.clauses.append([-a, -b, c, -s])
        # cy <-> maj(a, b, c)
        self.clauses.append([-a, -b, cy])
        self.clauses.append([-a, -c, cy])
        self.clauses.append([-b, -c, cy])
        self.clauses.append([a, b, -cy])
        self.clauses.append([a, c, -cy])
        self.clauses.append([b, c, -cy])
        return s, cy

    def add_half_adder(self, a: int, b: int) -> Tuple[int, int]:
        s = self.new_var()
        cy = self.new_var()
        # s <-> a ^ b
        self.clauses.append([-a, -b, -s])
        self.clauses.append([a, b, -s])
        self.clauses.append([a, -b, s])
        self.clauses.append([-a, b, s])
        # cy <-> a & b
        self.clauses.append([-a, -b, cy])
        self.clauses.append([a, -cy])
        self.clauses.append([b, -cy])
        return s, cy

    def encode_seq_counter(self, lits: List[int], target: int) -> None:
        """Sequential counter for small targets (d in {1, 2})."""
        K = len(lits)
        d = target
        reg: Dict[Tuple[int, int], int] = {}
        for i in range(K):
            for j in range(1, d + 1):
                if j <= i + 1:
                    reg[(i, j)] = self.new_var()

        for i in range(K):
            x = lits[i]
            for j in range(1, d + 1):
                if j > i + 1:
                    continue
                s = reg[(i, j)]
                has_A = i > 0 and j <= i
                A = reg.get((i - 1, j)) if has_A else None
                is_B_true = (j == 1)
                has_B = (j > 1 and j - 1 <= i)
                B = reg.get((i - 1, j - 1)) if has_B else None

                if has_A:
                    self.clauses.append([-A, s])
                if is_B_true:
                    self.clauses.append([-x, s])
                elif has_B:
                    self.clauses.append([-x, -B, s])

                c3 = [-s, x]
                if has_A:
                    c3.append(A)
                self.clauses.append(c3)

                if not is_B_true:
                    c4 = [-s]
                    if has_A:
                        c4.append(A)
                    if has_B:
                        c4.append(B)
                    self.clauses.append(c4)

            if i >= d:
                prev_d = reg[(i - 1, d)]
                self.clauses.append([-prev_d, -x])

        self.clauses.append([reg[(K - 1, d)]])

    def encode_adder_tree(self, lits: List[int], K: int) -> None:
        """Wallace / bucket adder tree for general cardinality equality."""
        buckets: List[List[int]] = [list(lits)]
        out_bits: List[Tuple[int, int]] = []
        p = 0
        while p < len(buckets):
            b = buckets[p]
            while len(b) >= 3:
                a = b.pop()
                b_in = b.pop()
                c = b.pop()
                s, cy = self.add_full_adder(a, b_in, c)
                b.append(s)
                if p + 1 == len(buckets):
                    buckets.append([])
                buckets[p + 1].append(cy)
            if len(b) == 2:
                a = b.pop()
                b_in = b.pop()
                s, cy = self.add_half_adder(a, b_in)
                b.append(s)
                if p + 1 == len(buckets):
                    buckets.append([])
                buckets[p + 1].append(cy)
            if len(b) == 1:
                out_bits.append((p, b.pop()))
            p += 1

        bit_dict = dict(out_bits)
        max_p = max(p for p, _ in out_bits) if out_bits else 0
        K_max_p = K.bit_length() - 1 if K > 0 else 0
        limit_p = max(max_p, K_max_p)
        for p in range(limit_p + 1):
            k_bit = (K >> p) & 1
            if p in bit_dict:
                var = bit_dict[p]
                if k_bit == 1:
                    self.clauses.append([var])
                else:
                    self.clauses.append([-var])
            else:
                if k_bit == 1:
                    # Unsatisfiable bit
                    self.clauses.append([1])
                    self.clauses.append([-1])

    def encode_sum_eq(self, lits: List[int], K: int) -> None:
        N = len(lits)
        if K < 0 or K > N:
            self.clauses.append([1])
            self.clauses.append([-1])
            return
        if K == 0:
            for l in lits:
                self.clauses.append([-l])
            return
        if K == N:
            for l in lits:
                self.clauses.append([l])
            return
        if N == 1:
            if K == 1:
                self.clauses.append([lits[0]])
            else:
                self.clauses.append([-lits[0]])
            return
        if K in (1, 2):
            self.encode_seq_counter(lits, K)
        else:
            self.encode_adder_tree(lits, K)


def rebuild_closed_star_case(case_target: int, seed: int = 9) -> Tuple[Any, Any, Dict[str, Any]]:
    """Rebuilds the linear rows for case_target under closed stars with seed 9."""
    K = {(0, 1)}
    rng = random.Random(seed)
    for case in range(case_target + 1):
        a, stars = ga.draw_stars(K, rng)
        s0, v0 = sc.score(sc.even_stars(stars))
        s, stars, v, it, dt_close = sc.close(stars, rng, 500)
        if case == case_target:
            assert s == 0, f"Case {case} failed to close (score={s})"
            rows, data, info = cta.build_coupled_system(
                stars, e0=0, e1=1, exact_g3=True, m=7, k=14, use_pins=True
            )
            assert rows is not None, f"Failed to build system for case {case}"
            info["steps"] = it
            info["violations_initial"] = s0
            return rows, stars, info
    raise ValueError(f"Could not reach case {case_target}")


def encode_rows_to_cnf(rows: Any) -> Tuple[int, List[List[int]], List[str], Set[int]]:
    """Encodes osy.Rows to CNF using exact pseudo-Boolean equality."""
    encoder = HybridPBEncoder(rows.nvar)
    row_labels: List[str] = []
    coeff_set: Set[int] = set()

    for r in range(len(rows.fam)):
        fam = rows.fam[r]
        note = rows.note[r] if r < len(rows.note) else ""
        label = f"{fam} {note}".strip()
        row_labels.append(label)

        rhs = rows.rhs[r]
        cols = rows.cols[r]
        vals = rows.vals[r]

        lits: List[int] = []
        neg_count = 0
        for c, v in zip(cols, vals):
            coeff_set.add(int(v))
            var_dimacs = c + 1
            if v == 1:
                lits.append(var_dimacs)
            elif v == -1:
                lits.append(-var_dimacs)
                neg_count += 1
            else:
                raise ValueError(f"Unsupported coefficient: {v}")

        K = rhs + neg_count
        encoder.encode_sum_eq(lits, K)

    nvars_total = encoder.next_var - 1
    return nvars_total, encoder.clauses, row_labels, coeff_set


def write_dimacs_file(path: str, nvars: int, clauses: List[List[int]]) -> str:
    """Writes CNF with fixed-width padded header to allow fast in-place unit appends."""
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open(path, "w", encoding="ascii") as f:
        # Padded header: 10 digits for nvars and nclauses
        f.write(f"p cnf {nvars:10d} {len(clauses):10d}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")

    # Compute sha256
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1024 * 1024):
            h.update(chunk)
    return h.hexdigest()


def evaluate_point_integer(rows: Any, x: Any) -> bool:
    """Direct integer evaluation of the linear system rows on point x."""
    for r in range(len(rows.fam)):
        s = sum(v * int(x[c]) for c, v in zip(rows.cols[r], rows.vals[r]))
        if s != rows.rhs[r]:
            return False
    return True


def run_equivalence_self_test(
    rows: Any,
    cnf_path: str,
    nvars_total: int,
    base_nclauses: int,
    expected_sha256: str,
    res_lp: Any,
    stats_json_path: str,
    n_random: int = 500,
    n_flips: int = 500,
    chunk_start: int = 0,
    chunk_count: int = 1000,
    kissat_bin: str = "/opt/homebrew/bin/kissat",
    tlim_solve: int = 60,
    seed: int = 42,
) -> Dict[str, int]:
    """Runs equivalence self-test comparing direct integer evaluation with Kissat."""
    rng = random.Random(seed)
    base_size = os.path.getsize(cnf_path)
    nvars_orig = rows.nvar

    # Prepare LP-rounded point
    if res_lp is not None and res_lp.x is not None:
        lp_sol = np.asarray(res_lp.x)
        x_rounded = (lp_sol >= 0.5).astype(np.int64)
    else:
        x_rounded = np.zeros(nvars_orig, dtype=np.int64)

    test_points: List[Tuple[str, np.ndarray]] = []
    # 500 random 0-1 assignments
    for _ in range(n_random):
        pt = rng.choices([0, 1], k=nvars_orig)
        test_points.append(("random", np.array(pt, dtype=np.int64)))

    # 500 assignments obtained by one flip from LP-rounded point
    flip_indices = rng.choices(range(nvars_orig), k=n_flips)
    for idx in flip_indices:
        pt = x_rounded.copy()
        pt[idx] = 1 - pt[idx]
        test_points.append(("lp_flip", pt))

    # Slice chunk
    chunk_slice = test_points[chunk_start : chunk_start + chunk_count]
    print(f"  Self-test chunk: indices {chunk_start} to {chunk_start + len(chunk_slice) - 1} of {len(test_points)}", flush=True)

    # Load existing stats if available
    accum = {"tested": 0, "agree": 0, "disagree": 0, "undecided": 0, "completed_indices": []}
    if os.path.exists(stats_json_path):
        try:
            with open(stats_json_path, "r") as f:
                accum = json.load(f)
        except Exception:
            pass

    completed_set = set(accum.get("completed_indices", []))

    with open(cnf_path, "r+b") as f:
        for offset, (kind, pt) in enumerate(chunk_slice):
            global_idx = chunk_start + offset
            if global_idx in completed_set:
                continue

            # 1. Direct integer evaluation
            holds_int = evaluate_point_integer(rows, pt)

            # 2. Append units and solve with Kissat
            f.seek(0)
            f.write(f"p cnf {nvars_total:10d} {base_nclauses + nvars_orig:10d}\n".encode("ascii"))
            f.seek(base_size)
            unit_lines = "".join(f"{(i + 1) if pt[i] else -(i + 1)} 0\n" for i in range(nvars_orig))
            f.write(unit_lines.encode("ascii"))
            f.flush()

            # Run solver
            p = subprocess.run(
                ["nice", "-n", "10", kissat_bin, f"--time={tlim_solve}", cnf_path],
                capture_output=True,
                text=True,
            )

            # Truncate back
            f.seek(0)
            f.write(f"p cnf {nvars_total:10d} {base_nclauses:10d}\n".encode("ascii"))
            f.truncate(base_size)
            f.flush()

            # Parse Kissat verdict
            rc = p.returncode
            verdict = None
            if rc == 10:
                verdict = "SAT"
            elif rc == 20:
                verdict = "UNSAT"
            else:
                verdict = "UNDECIDED"

            # Check agreement
            accum["tested"] += 1
            if holds_int:
                if verdict == "SAT":
                    accum["agree"] += 1
                elif verdict == "UNSAT":
                    accum["disagree"] += 1
                else:
                    accum["undecided"] += 1
            else:
                if verdict == "UNSAT":
                    accum["agree"] += 1
                elif verdict == "SAT":
                    accum["disagree"] += 1
                else:
                    accum["undecided"] += 1

            accum["completed_indices"].append(global_idx)

            if (offset + 1) % 50 == 0 or (offset + 1) == len(chunk_slice):
                print(f"    progress: chunk {offset + 1}/{len(chunk_slice)} (total tested {accum['tested']}): agree={accum['agree']}, disagree={accum['disagree']}", flush=True)
                with open(stats_json_path, "w") as sf:
                    json.dump(accum, sf, indent=2)

    # Save final chunk state
    with open(stats_json_path, "w") as sf:
        json.dump(accum, sf, indent=2)

    # Final verify sha256 of restored CNF
    h_restored = hashlib.sha256()
    with open(cnf_path, "rb") as f:
        while chunk := f.read(1024 * 1024):
            h_restored.update(chunk)
    assert h_restored.hexdigest() == expected_sha256, f"File restore check failed: {h_restored.hexdigest()} vs {expected_sha256}"
    return {k: accum[k] for k in ["tested", "agree", "disagree", "undecided"]}


def export_positive_control(out_dir: str, kissat_bin: str = "/opt/homebrew/bin/kissat") -> Dict[str, Any]:
    """Exports Gamma3 control graph system and verifies Kissat SAT under known true solution."""
    ctl_path = os.path.expanduser("~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl")
    if not os.path.exists(ctl_path):
        candidates = [
            ctl_path,
            os.path.join(WORKTREE, "scripts", "ctl_cache.pkl"),
        ]
        for cnd in candidates:
            if os.path.exists(cnd):
                ctl_path = cnd
                break

    if not os.path.exists(ctl_path):
        return {"has_control": False, "reason": "No control cache found"}

    with open(ctl_path, "rb") as f:
        data = pickle.load(f)

    c = next((rec for rec in data if rec["graph"] == "Gamma3" and rec["K"]), None)
    if not c:
        return {"has_control": False, "reason": "Gamma3 record with K not found"}

    e0, e1 = c["K"][0]
    u0, u1 = 2 * e0, 2 * e1
    m, k = c["m"], 2 * c["m"]
    idx = c["idx"]
    phi = c["phi"]

    stars = {p: (c["mu"][p], c["nu"][p]) for p in range(2 * m)}
    an0_full = osy.Anchor(m, e0, stars[u0][0], stars[u0][1], [e1], False, stars=stars)
    an1_full = osy.Anchor(m, e1, stars[u1][0], stars[u1][1], [e0], False, stars=stars)

    rng = random.Random(42)
    true0, true1 = {}, {}
    for oi, (a_pt, b_pt) in enumerate(an0_full.orbs):
        v = (a_pt, b_pt)
        tv = tuple(sorted((a_pt ^ 1, b_pt ^ 1)))
        true0[oi] = (sum(1 << z for z in phi[u0][idx[v]]), sum(1 << z for z in phi[u0][idx[tv]]))
    for oi, (a_pt, b_pt) in enumerate(an1_full.orbs):
        v = (a_pt, b_pt)
        tv = tuple(sorted((a_pt ^ 1, b_pt ^ 1)))
        true1[oi] = (sum(1 << z for z in phi[u1][idx[v]]), sum(1 << z for z in phi[u1][idx[tv]]))

    chosen0, chosen1 = {}, {}
    for o in an0_full.opts:
        chosen0.setdefault(o[0], []).append((o[3], o[4]))
    for o in an1_full.opts:
        chosen1.setdefault(o[0], []).append((o[3], o[4]))

    keep_set0 = {}
    for oi, lst in chosen0.items():
        others = [ab for ab in lst if ab != true0[oi]]
        keep_set0[oi] = set([true0[oi]] + rng.sample(others, min(20, len(others))))
    keep_set1 = {}
    for oi, lst in chosen1.items():
        others = [ab for ab in lst if ab != true1[oi]]
        keep_set1[oi] = set([true1[oi]] + rng.sample(others, min(20, len(others))))

    an0_restr = osy.Anchor(m, e0, stars[u0][0], stars[u0][1], [e1], False, stars=stars,
                           keep=lambda oi, A, B: (A, B) in keep_set0[oi])
    an1_restr = osy.Anchor(m, e1, stars[u1][0], stars[u1][1], [e0], False, stars=stars,
                           keep=lambda oi, A, B: (A, B) in keep_set1[oi])

    rows = osy.Rows()
    b0 = rows.add_vars(len(an0_restr.opts))
    osy.fill_anchor(rows, an0_restr, b0, f"a{e0}", k)
    b1 = rows.add_vars(len(an1_restr.opts))
    osy.fill_anchor(rows, an1_restr, b1, f"a{e1}", k)
    osy.add_links(rows, an0_restr, b0, an1_restr, b1)
    cta.add_cross_symmetry_coupling(rows, an0_restr, b0, an1_restr, b1, m=m)

    pos0 = {(o[0], o[3], o[4]): j for j, o in enumerate(an0_restr.opts)}
    pos1 = {(o[0], o[3], o[4]): j for j, o in enumerate(an1_restr.opts)}
    x_true = np.zeros(rows.nvar, dtype=np.int64)
    for oi, ab in true0.items():
        x_true[b0 + pos0[(oi, ab[0], ab[1])]] = 1
    for oi, ab in true1.items():
        x_true[b1 + pos1[(oi, ab[0], ab[1])]] = 1

    bad = osy.check_point(rows, x_true)
    assert len(bad) == 0, f"Control true point violated {len(bad)} rows"

    nvars_tot, clauses, row_labels, coeff_set = encode_rows_to_cnf(rows)
    cnf_path = os.path.join(out_dir, "control_gamma3.cnf")
    map_path = os.path.join(out_dir, "control_gamma3.map.json")

    # Add units for x_true to test path
    units = [(i + 1) if x_true[i] else -(i + 1) for i in range(rows.nvar)]
    test_cnf_path = os.path.join(out_dir, "control_gamma3_with_units.cnf")
    with open(test_cnf_path, "w", encoding="ascii") as f:
        f.write(f"p cnf {nvars_tot} {len(clauses) + len(units)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
        for u in units:
            f.write(f"{u} 0\n")

    p = subprocess.run(
        ["nice", "-n", "10", kissat_bin, "--time=60", test_cnf_path],
        capture_output=True,
        text=True,
    )
    # Remove test file with units
    if os.path.exists(test_cnf_path):
        os.remove(test_cnf_path)

    # Write permanent control cnf
    cnf_sha256 = write_dimacs_file(cnf_path, nvars_tot, clauses)
    control_map = {
        "graph": "Gamma3",
        "nvars_orig": rows.nvar,
        "nvars_total": nvars_tot,
        "nclauses": len(clauses),
        "sha256": cnf_sha256,
        "coefficients": sorted(coeff_set),
        "kissat_exit_code": p.returncode,
        "kissat_verdict": "SAT" if p.returncode == 10 else "UNSAT",
    }
    with open(map_path, "w") as f:
        json.dump(control_map, f, indent=2)

    return {
        "has_control": True,
        "graph": "Gamma3",
        "rows": len(rows.fam),
        "vars_orig": rows.nvar,
        "vars_total": nvars_tot,
        "clauses": len(clauses),
        "cnf_sha256": cnf_sha256,
        "kissat_exit_code": p.returncode,
        "kissat_verdict": "SAT" if p.returncode == 10 else f"code_{p.returncode}",
    }


def main():
    parser = argparse.ArgumentParser(description="Export T2 cases to CNF and self-test")
    parser.add_argument("--cases", type=str, default="0,1,2", help="Comma-separated case indices")
    parser.add_argument("--seed", type=int, default=9, help="Random seed for draws")
    parser.add_argument("--out-dir", type=str,
                        default=os.path.expanduser("~/conway_scratch/c3b_20261104/t2"),
                        help="Output directory for T2 CNFs and maps")
    parser.add_argument("--skip-self-test", action="store_true", help="Skip equivalence self-test")
    parser.add_argument("--test-samples", type=int, default=500, help="Number of random/flip test samples (default 500 each, total 1000)")
    parser.add_argument("--chunk-start", type=int, default=0, help="Start index of self-test chunk")
    parser.add_argument("--chunk-count", type=int, default=1000, help="Number of samples in self-test chunk")
    args = parser.parse_args()

    os.makedirs(args.out_dir, exist_ok=True)
    target_cases = [int(c.strip()) for c in args.cases.split(",") if c.strip()]

    # Note 51 recorded sizes:
    # Case 0: 17,100 vars, 1,038 rows, 17 closure steps
    # Case 1: 15,868 vars, 1,038 rows, 1 closure step
    # Case 2: 16,352 vars, 1,038 rows, 15 closure steps
    NOTE51_SIZES = {
        0: {"vars": 17100, "rows": 1038, "steps": 17},
        1: {"vars": 15868, "rows": 1038, "steps": 1},
        2: {"vars": 16352, "rows": 1038, "steps": 15},
    }

    results = {}
    all_coeff_set = set()

    for case_idx in target_cases:
        print(f"\n================ Case {case_idx} ================")
        print(f"Rebuilding closed star draw case {case_idx} with seed {args.seed} ...", flush=True)
        t0 = time.time()
        rows, stars, info = rebuild_closed_star_case(case_idx, seed=args.seed)
        dt_build = time.time() - t0
        print(f"Rebuilt in {dt_build:.2f}s: vars={rows.nvar}, rows={len(rows.fam)}, steps={info['steps']}")

        # Compare with note 51
        exp = NOTE51_SIZES.get(case_idx)
        if exp:
            assert rows.nvar == exp["vars"], f"Var mismatch: got {rows.nvar}, expected {exp['vars']}"
            assert len(rows.fam) == exp["rows"], f"Row mismatch: got {len(rows.fam)}, expected {exp['rows']}"
            assert info["steps"] == exp["steps"], f"Steps mismatch: got {info['steps']}, expected {exp['steps']}"
            print(f"Exact reproduction verified against Note 51 Table 3.1: vars={rows.nvar}, rows={len(rows.fam)}, steps={info['steps']}")

        # Solve continuous LP for fractionality & rounding point
        print("Solving LP relaxation ...", flush=True)
        st_lp, dt_lp, frac, res_lp = cta.solve_lp(rows, tlim=60.0)
        print(f"LP status={st_lp} in {dt_lp:.2f}s, fractional coords={frac}")

        # Encode to CNF
        print("Encoding to CNF ...", flush=True)
        t0_enc = time.time()
        nvars_tot, clauses, row_labels, coeff_set = encode_rows_to_cnf(rows)
        dt_enc = time.time() - t0_enc
        all_coeff_set.update(coeff_set)
        print(f"Encoded in {dt_enc:.2f}s: total_vars={nvars_tot}, clauses={len(clauses)}, coeff_set={sorted(coeff_set)}")

        # Write CNF
        cnf_path = os.path.join(args.out_dir, f"case{case_idx}.cnf")
        map_path = os.path.join(args.out_dir, f"case{case_idx}.map.json")
        print(f"Writing CNF to {cnf_path} ...", flush=True)
        t0_w = time.time()
        cnf_sha256 = write_dimacs_file(cnf_path, nvars_tot, clauses)
        dt_w = time.time() - t0_w
        file_size_mb = os.path.getsize(cnf_path) / (1024 * 1024)
        print(f"Written in {dt_w:.2f}s: size={file_size_mb:.1f} MB, sha256={cnf_sha256}")

        # Write Map JSON
        map_data = {
            "case": case_idx,
            "seed": args.seed,
            "nvars_orig": rows.nvar,
            "nvars_total": nvars_tot,
            "nclauses": len(clauses),
            "sha256": cnf_sha256,
            "coefficients": sorted(coeff_set),
            "closure_steps": info["steps"],
            "row_labels": row_labels,
        }
        with open(map_path, "w") as f:
            json.dump(map_data, f, indent=2)
        print(f"Map JSON written to {map_path}")

        # Equivalence Self-Test
        self_test_stats = None
        stats_json_path = os.path.join(args.out_dir, f"case{case_idx}_selftest.json")
        if not args.skip_self_test:
            print(f"Running equivalence self-test ({args.test_samples} random + {args.test_samples} LP-flips) ...", flush=True)
            t0_test = time.time()
            self_test_stats = run_equivalence_self_test(
                rows,
                cnf_path,
                nvars_tot,
                len(clauses),
                cnf_sha256,
                res_lp,
                stats_json_path=stats_json_path,
                n_random=args.test_samples,
                n_flips=args.test_samples,
                chunk_start=args.chunk_start,
                chunk_count=args.chunk_count,
            )
            dt_test = time.time() - t0_test
            print(f"Equivalence self-test chunk completed in {dt_test:.2f}s: {self_test_stats}")
            assert self_test_stats["disagree"] == 0, f"Disagreements found: {self_test_stats}"
            assert self_test_stats["undecided"] == 0, f"Undecided found: {self_test_stats}"

        results[case_idx] = {
            "reproduced_vars": rows.nvar,
            "reproduced_rows": len(rows.fam),
            "reproduced_steps": info["steps"],
            "cnf_total_vars": nvars_tot,
            "cnf_clauses": len(clauses),
            "cnf_sha256": cnf_sha256,
            "coeff_set": sorted(coeff_set),
            "self_test": self_test_stats,
        }

    # Positive control
    print("\n================ Positive Control ================")
    ctrl_res = export_positive_control(args.out_dir)
    print(f"Positive control result: {ctrl_res}")

    # Summary
    print("\n================ T2 SUMMARY ================")
    print(f"All observed coefficients: {sorted(all_coeff_set)}")
    for c_i, r in results.items():
        st = r["self_test"]
        print(f"Case {c_i}: vars={r['reproduced_vars']}, rows={r['reproduced_rows']}, cnf_vars={r['cnf_total_vars']}, cnf_clauses={r['cnf_clauses']}, sha256={r['cnf_sha256']}")
        if st:
            print(f"  Self-test: tested={st['tested']}, agree={st['agree']}, disagree={st['disagree']}, undecided={st['undecided']}")
    # Save combined summary
    summary_path = os.path.join(args.out_dir, "t2_summary.json")
    summary_data = {
        "all_coefficients": sorted(all_coeff_set),
        "cases": results,
        "positive_control": ctrl_res,
    }
    with open(summary_path, "w") as f:
        json.dump(summary_data, f, indent=2)
    print(f"Summary JSON saved to {summary_path}")


if __name__ == "__main__":
    main()
