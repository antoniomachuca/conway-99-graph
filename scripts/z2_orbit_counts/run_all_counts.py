"""Master Execution Runner for Substructure and Involution Counting Pipeline.

Sequentially executes:
1. Method 1 (combinatorial search) across all 5 positive controls:
   Paley(9), BvLS(243), Gamma3, Gamma4, and Gamma' (twin243).
2. Method 2 (algebraic / matrix / closed-form) across all 5 positive controls.
3. Automated verification via verify_counts.py checking that the two methods agree cell by cell.
4. Generates consolidated master CSVs:
   - scripts/z2_orbit_counts/global_counts.csv
   - scripts/z2_orbit_counts/involution_counts.csv
   - scripts/z2_orbit_counts/involution_classes_summary.csv
5. Generates Markdown summary tables formatted for docs/hz2_paths/42_count_data.md.

All sub-processes are launched via python3 -I under scripts/z2_q0_parity/run_child.py.
"""

import csv
import os
import shutil
import subprocess
import sys
import time
from typing import Dict, List

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
SCRIPTS_DIR = os.path.join(REPO_ROOT, "scripts")
RUN_CHILD = os.path.join(SCRIPTS_DIR, "z2_q0_parity", "run_child.py")

GRAPHS = [
    ("paley9", "Paley9"),
    ("bvls", "BvLS"),
    ("twin243", "Gamma'"),
    ("gamma3", "Gamma3"),
    ("gamma4", "Gamma4"),
]


def run_cmd(cmd: List[str], desc: str, timeout_sec: int = 240) -> float:
    """Run command under run_child.py wrapper."""
    print(f"\n--- [RUN] {desc} ---")
    full_cmd = [
        sys.executable,
        "-I",
        RUN_CHILD,
        str(timeout_sec),
        "--",
        *cmd,
    ]
    t0 = time.time()
    res = subprocess.run(full_cmd, cwd=REPO_ROOT)
    elapsed = time.time() - t0
    if res.returncode != 0:
        print(f"ERROR: {desc} failed with exit code {res.returncode}", file=sys.stderr)
        sys.exit(res.returncode)
    print(f"--- [OK] {desc} finished in {elapsed:.2f}s ---")
    return elapsed


def main():
    t_start = time.time()
    print("====================================================================")
    print("Starting Substructure & Involution Counting Full Pipeline")
    print(f"Repository Root: {REPO_ROOT}")
    print("====================================================================")

    out_dir = HERE
    scratch_dir = os.path.expanduser("~/conway_scratch/orbit_counts_20261031")
    os.makedirs(scratch_dir, exist_ok=True)

    g_m1_csv = os.path.join(out_dir, "global_counts_method1.csv")
    g_m2_csv = os.path.join(out_dir, "global_counts_method2.csv")
    inv_m1_csv = os.path.join(out_dir, "involution_counts_method1.csv")
    inv_m2_csv = os.path.join(out_dir, "involution_counts_method2.csv")

    # Remove stale files
    for p in [g_m1_csv, g_m2_csv, inv_m1_csv, inv_m2_csv]:
        if os.path.exists(p):
            os.remove(p)

    method1_script = os.path.join(HERE, "method1_search.py")
    method2_script = os.path.join(HERE, "method2_algebraic.py")
    verify_script = os.path.join(HERE, "verify_counts.py")

    # 1. Execute Method 1 for all graphs
    print("\n>>> STEP 1: Executing Method 1 (Combinatorial Search)...")
    for g_arg, g_name in GRAPHS:
        cmd = [
            sys.executable,
            "-I",
            method1_script,
            "--graph",
            g_arg,
            "--out_global",
            g_m1_csv,
            "--out_inv",
            inv_m1_csv,
        ]
        run_cmd(cmd, f"Method 1 on {g_name}", timeout_sec=120)

    # 2. Execute Method 2 for all graphs
    print("\n>>> STEP 2: Executing Method 2 (Algebraic / Closed-Form)...")
    for g_arg, g_name in GRAPHS:
        cmd = [
            sys.executable,
            "-I",
            method2_script,
            "--graph",
            g_arg,
            "--out_global",
            g_m2_csv,
            "--out_inv",
            inv_m2_csv,
        ]
        run_cmd(cmd, f"Method 2 on {g_name}", timeout_sec=120)

    # 3. Run automated cross-verification
    print("\n>>> STEP 3: Automated Cell-by-Cell Cross-Verification...")
    v_cmd = [
        sys.executable,
        "-I",
        verify_script,
        "--global_m1",
        g_m1_csv,
        "--global_m2",
        g_m2_csv,
        "--inv_m1",
        inv_m1_csv,
        "--inv_m2",
        inv_m2_csv,
    ]
    run_cmd(v_cmd, "Cross-Verification (Method 1 vs Method 2 & Paley Ground Truth)", timeout_sec=30)

    # 4. Generate Master Consolidated CSVs
    print("\n>>> STEP 4: Generating Consolidated Master CSVs...")
    master_global = os.path.join(out_dir, "global_counts.csv")
    master_inv = os.path.join(out_dir, "involution_counts.csv")
    master_summary = os.path.join(out_dir, "involution_classes_summary.csv")

    shutil.copyfile(g_m1_csv, master_global)
    shutil.copyfile(inv_m1_csv, master_inv)

    # Build involution classes summary
    with open(master_inv, "r", encoding="utf-8") as f:
        inv_rows = list(csv.DictReader(f))

    # Group by iso_class
    class_groups: Dict[str, List[dict]] = {}
    for r in inv_rows:
        iso = r["iso_class"]
        class_groups.setdefault(iso, []).append(r)

    summary_rows = []
    for g_arg, g_name in GRAPHS:
        iso = f"{g_name}_class0"
        rows = class_groups.get(iso, [])
        if not rows:
            continue
        rep = rows[0]
        orbit_size = len(rows)
        s_row = {
            "graph": g_name,
            "iso_class": iso,
            "orbit_size": orbit_size,
            "m": rep["m"],
            "K_size": rep["K_size"],
            "K_type": rep["K_type"],
            "P_t": rep["P_t"],
            "E": rep["E"],
            "fixed_K3": rep["fixed_K3"],
            "fixed_C4": rep["fixed_C4"],
            "fixed_C5": rep["fixed_C5"],
            "fixed_C6": rep["fixed_C6"],
            "fixed_grids_through_a": rep["fixed_grids_through_a"],
            "fixed_K13": rep["fixed_K13"],
            "fixed_P4": rep["fixed_P4"],
            "fixed_K2xK3": rep["fixed_K2xK3"],
        }
        summary_rows.append(s_row)

    sum_fields = [
        "graph",
        "iso_class",
        "orbit_size",
        "m",
        "K_size",
        "K_type",
        "P_t",
        "E",
        "fixed_K3",
        "fixed_C4",
        "fixed_C5",
        "fixed_C6",
        "fixed_grids_through_a",
        "fixed_K13",
        "fixed_P4",
        "fixed_K2xK3",
    ]
    with open(master_summary, "w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=sum_fields)
        writer.writeheader()
        writer.writerows(summary_rows)

    print(f"Wrote master global counts: {master_global}")
    print(f"Wrote master involution counts: {master_inv} ({len(inv_rows)} rows)")
    print(f"Wrote master involution summary: {master_summary} ({len(summary_rows)} rows)")

    # 5. Generate Markdown summary table
    print("\n>>> STEP 5: Generating Markdown Tables...")
    with open(master_global, "r", encoding="utf-8") as f:
        global_rows = {r["graph"]: r for r in csv.DictReader(f)}

    md_lines = []
    md_lines.append("### Substructure & Involution Fixed Counts on Positive Controls")
    md_lines.append("")
    md_lines.append(
        "| Graph | $|V|$ | $k$ | Class Orbit Size | $|K|$ | $K$ Type | $P^t$ | $E = P^t - 2|K|$ | "
        "Global $K_3$ ($t$-fixed) | Global $C_4$ ($t$-fixed) | Global $C_5$ ($t$-fixed) | "
        "Global $C_6$ ($t$-fixed) | Grids ($t$-fixed) | $n_3$ | $H - H_0$ |"
    )
    md_lines.append(
        "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"
    )

    k_type_latex = {
        "K2": "$K_2$",
        "K11": "$K_{11}$",
        "K1_join_(K4+K2+K4)": "$K_1 \\mathbin{\\nabla} (K_4 \\sqcup K_2 \\sqcup K_4)$",
        "K1_join_(K6+K4)": "$K_1 \\mathbin{\\nabla} (K_6 \\sqcup K_4)$",
    }

    graph_latex = {
        "Paley9": "Paley(9)",
        "BvLS": "BvLS",
        "Gamma'": "$\\Gamma'$",
        "Gamma3": "$\\Gamma_3$",
        "Gamma4": "$\\Gamma_4$",
    }

    for s in summary_rows:
        g = s["graph"]
        gr = global_rows[g]
        k_tex = k_type_latex.get(s["K_type"], s["K_type"])
        g_tex = graph_latex.get(g, g)

        k3_str = f"{int(gr['triangles_K3']):,} ({int(s['fixed_K3']):,})"
        c4_str = f"{int(gr['induced_C4']):,} ({int(s['fixed_C4']):,})"
        c5_str = f"{int(gr['induced_C5']):,} ({int(s['fixed_C5']):,})"
        c6_str = f"{int(gr['induced_C6_H']):,} ({int(s['fixed_C6']):,})"
        grid_str = f"{int(gr['grids_K3xK3']):,} ({int(s['fixed_grids_through_a']):,})"
        n3_str = f"{int(gr['n3_disjoint_2edges']):,}"
        h_diff_str = f"{int(gr['H_minus_H0']):,}"
        p_t_str = f"{int(s['P_t']):,}"
        e_str = f"{int(s['E']):,}"

        line = (
            f"| {g_tex} | {gr['n']} | {gr['k']} | {s['orbit_size']} | "
            f"{s['K_size']} | {k_tex} | {p_t_str} | {e_str} | {k3_str} | {c4_str} | {c5_str} | "
            f"{c6_str} | {grid_str} | {n3_str} | {h_diff_str} |"
        )
        md_lines.append(line)

    md_lines.append("")
    md_lines.append(
        "*Note on automorphism groups*: The |Aut| column has been removed. 103,680 (previously cited for BvLS) is not divisible by 243 and thus impossible for a vertex-transitive graph on 243 vertices. Labels 864 and 3888 for $\\Gamma_3$ and $\\Gamma_4$ originate from file names (`gamma3_aut864.edges`, `gamma4_aut3888.edges`) and are not asserted as verified mathematical group orders."
    )

    md_lines.append("")
    md_lines.append("### Secondary Graphlets Table (Prisms, Claws, Paths)")
    md_lines.append("")
    md_lines.append(
        "| Graph | Global $K_2 \\square K_3$ ($t$-fixed) | Global $K_{1,3}$ ($t$-fixed) | Global $P_4$ ($t$-fixed) | Reimbayev $H_0$ |"
    )
    md_lines.append("|---|---|---|---|---|")
    for s in summary_rows:
        g = s["graph"]
        gr = global_rows[g]
        g_tex = graph_latex.get(g, g)
        prism_str = f"{int(gr['prism_K2xK3_3edges']):,} ({int(s['fixed_K2xK3']):,})"
        k13_str = f"{int(gr['induced_K13']):,} ({int(s['fixed_K13']):,})"
        p4_str = f"{int(gr['induced_P4']):,} ({int(s['fixed_P4']):,})"
        h0_str = f"{int(gr['Reimbayev_H0']):,}"
        md_lines.append(f"| {g_tex} | {prism_str} | {k13_str} | {p4_str} | {h0_str} |")

    md_table_path = os.path.join(out_dir, "summary_tables.md")
    with open(md_table_path, "w", encoding="utf-8") as f:
        f.write("\n".join(md_lines) + "\n")
    print(f"Wrote Markdown summary tables to {md_table_path}")

    total_time = time.time() - t_start
    print("\n====================================================================")
    print(f"ALL PIPELINE STAGES COMPLETED SUCCESSFULLY IN {total_time:.2f}s!")
    print("====================================================================")


if __name__ == "__main__":
    main()
