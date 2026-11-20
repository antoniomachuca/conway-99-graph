#!/usr/bin/env python3
"""Python Driver for z2_custom_search (Milestone 1 Prototype).

Provides command-line glue and control runners for the C++ custom search engine:
  - Supports graph types: r02, r18, r19, kdeg3, gamma3, gamma4.
  - Supports modes: solve, count, probe.
  - Handles positive controls (Gamma3, Gamma4) via q0_ctl.pkl and data/controls/.
  - Executes C++ engine under `nice -n 10` and `caffeinate -i`.
"""

import argparse
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SCRATCH_BASE = os.path.expanduser("~/conway_scratch/custom_search_20261101")
BIN_PATH = os.path.join(SCRATCH_BASE, "bin", "z2_search")
CONTROLS_DIR = os.path.join(SCRATCH_BASE, "controls")
LOGS_DIR = os.path.join(SCRATCH_BASE, "logs")

# Control cache candidates
CACHE_CANDIDATES = [
    "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl",
    os.path.join(HERE, "..", "data", "controls", "controls_compact.pkl.gz"),
    os.path.join(HERE, "..", "..", "data", "controls", "controls_compact.pkl.gz"),
]


def ensure_binary():
    """Ensure that the C++ search engine binary is compiled."""
    if os.path.isfile(BIN_PATH) and os.access(BIN_PATH, os.X_OK):
        return BIN_PATH
    print(f"[driver] Compiling z2_search to {BIN_PATH}...")
    os.makedirs(os.path.join(SCRATCH_BASE, "bin"), exist_ok=True)
    res = subprocess.run(["make", "-C", HERE], capture_output=True, text=True)
    if res.returncode != 0:
        print("[driver] Build error:", res.stderr, file=sys.stderr)
        sys.exit(1)
    if not os.path.isfile(BIN_PATH):
        print(f"[driver] Error: binary not found at {BIN_PATH}", file=sys.stderr)
        sys.exit(1)
    return BIN_PATH


def export_control_instance(graph_name):
    """Export Gamma3 or Gamma4 control parameters to JSON for C++ consumption."""
    os.makedirs(CONTROLS_DIR, exist_ok=True)
    out_json = os.path.join(CONTROLS_DIR, f"{graph_name}_inst.json")
    if os.path.exists(out_json):
        return out_json

    # Try loading from q0_ctl.pkl
    cache_path = None
    for cand in CACHE_CANDIDATES:
        if os.path.isfile(cand):
            cache_path = cand
            break

    if not cache_path:
        raise RuntimeError("No control cache found for Gamma3/Gamma4.")

    # Include both local scripts and worktree scripts
    worktree_scripts = "/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes/scripts"
    for p in [worktree_scripts, os.path.join(HERE, ".."), os.path.join(HERE, "..", "..")]:
        if os.path.isdir(p) and p not in sys.path:
            sys.path.insert(0, p)
    try:
        from z2_kempty_algebra.harness import load_controls
    except ImportError:
        from scripts.z2_kempty_algebra.harness import load_controls

    controls = load_controls(cache_path)
    target_name = "Gamma3" if graph_name.lower() == "gamma3" else "Gamma4"
    matches = [c for c in controls if c.graph == target_name]
    if not matches:
        raise RuntimeError(f"No control data found for {target_name} in {cache_path}")

    ctl0 = matches[0]
    data = {
        "graph": ctl0.graph,
        "m": ctl0.m,
        "no": ctl0.no,
        "k": ctl0.k,
        "E": [[int(x) for x in row] for row in ctl0.E],
        "k_orbits": [int(x) for x in ctl0.k_orbits],
        "mate": [int(x) for x in ctl0.mate],
    }

    with open(out_json, "w") as f:
        json.dump(data, f)
    return out_json


def run_search(graph_type, mode, max_depth, timeout, samples, seed, verbose, output_json):
    bin_path = ensure_binary()
    os.makedirs(LOGS_DIR, exist_ok=True)

    input_json = None
    if graph_type in ("gamma3", "gamma4"):
        input_json = export_control_instance(graph_type)

    cmd = [
        "nice", "-n", "10",
        "caffeinate", "-i",
        bin_path,
        "--graph-type", graph_type,
        "--mode", mode,
        "--max-depth", str(max_depth),
        "--timeout", str(timeout),
        "--samples", str(samples),
        "--seed", str(seed),
    ]
    if input_json:
        cmd.extend(["--input-json", input_json])
    if output_json:
        cmd.extend(["--output-json", output_json])
    if verbose:
        cmd.append("--verbose")

    if verbose:
        print(f"[driver] Running: {' '.join(cmd)}")

    start_t = time.time()
    res = subprocess.run(cmd, capture_output=True, text=True)
    elapsed = time.time() - start_t

    if res.returncode != 0:
        print(f"[driver] Error running search (rc={res.returncode}):", file=sys.stderr)
        print(res.stderr, file=sys.stderr)
        sys.exit(res.returncode)

    stdout = res.stdout.strip()
    try:
        data = json.loads(stdout)
    except json.JSONDecodeError:
        print("[driver] Raw output:", stdout)
        return

    # Print clean summary
    print(f"============================================================")
    print(f" Custom Search Engine Result: {graph_type.upper()} ({mode.upper()})")
    print(f"============================================================")
    print(f" Status:          {data.get('status')}")
    print(f" Nodes Visited:   {data.get('nodes_visited')}")
    print(f" Solutions Found: {data.get('solutions_found')}")
    if mode == "probe":
        print(f" Knuth Estimate:  {data.get('knuth_estimate'):.4e} (Solutions)")
        if "tree_nodes_estimate" in data:
            print(f" Tree Nodes Est:  {data.get('tree_nodes_estimate'):.4e} (Mean)")
            print(f" Tree Nodes Med:  {data.get('tree_nodes_median'):.4e} (Median)")
    print(f" C++ Elapsed:     {data.get('elapsed_seconds', 0.0):.4f} s (Wall: {elapsed:.4f} s)")
    
    depth_counts = data.get("depth_counts", [])
    active_depths = [(d, count) for d, count in enumerate(depth_counts) if count > 0]
    if active_depths:
        print(f" Depth Counts:")
        for d, count in active_depths[:10]:
            print(f"   Depth {d:2d}: {count:8d} nodes")
        if len(active_depths) > 10:
            print(f"   ... ({len(active_depths) - 10} deeper levels omitted)")
    print(f"============================================================")


def main():
    parser = argparse.ArgumentParser(description="Driver for z2_custom_search prototype.")
    parser.add_argument("--graph-type", default="r02", choices=["r02", "r18", "r19", "kdeg3", "gamma3", "gamma4", "r01", "r00"],
                        help="Graph / K-type target")
    parser.add_argument("--mode", default="solve", choices=["solve", "count", "probe"],
                        help="Search mode")
    parser.add_argument("--max-depth", type=int, default=42,
                        help="Maximum row depth")
    parser.add_argument("--timeout", type=float, default=1800.0,
                        help="Timeout in seconds")
    parser.add_argument("--samples", type=int, default=100,
                        help="Number of random walk samples (probe mode)")
    parser.add_argument("--seed", type=int, default=20261101,
                        help="Random seed")
    parser.add_argument("--output-json", default=None,
                        help="Path to save result JSON")
    parser.add_argument("--verbose", action="store_true",
                        help="Verbose output")

    args = parser.parse_args()
    run_search(
        graph_type=args.graph_type,
        mode=args.mode,
        max_depth=args.max_depth,
        timeout=args.timeout,
        samples=args.samples,
        seed=args.seed,
        verbose=args.verbose,
        output_json=args.output_json,
    )


if __name__ == "__main__":
    main()
