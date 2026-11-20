"""Screen: number of induced K3xK3 grids through each line (triangle) of the control graphs.

Candidate law (EXPLORED, a screen only): in an srg(v, k, 1, 2) every line lies in
g(T) == k/2 - 1 (mod 2) grids.  At k = 14 every line would lie in an even number of grids;
with Theorem P' (at most 2 through a line at the fixed vertex) K would be a union of cycles.
Run:  python3 -I screen_line_grids.py [CONTROL_DATA_DIR]
"""
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "z2_q0_global"))
sys.path.insert(0, os.path.dirname(HERE))
import z2_nontwin_controls as zc  # noqa: E402
from screen_grid import grids_at  # noqa: E402


def lines_of(H, adj):
    """The six lines of a grid: its triangles."""
    Hs = sorted(H)
    out = set()
    for i, x in enumerate(Hs):
        for y in Hs[i + 1:]:
            if y in adj[x]:
                (z,) = adj[x] & adj[y]
                out.add(frozenset((x, y, z)))
    assert len(out) == 6
    return out


def main():
    d = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.dirname(HERE)),
                                                           "data", "controls")
    graphs = [("Paley9", zc.paley9())] + [(n, zc.load_graph(d, s)[0]) for n, s in zc.GRAPHS]
    for name, adj in graphs:
        v, k = len(adj), len(adj[0])
        grids = set()
        for a in range(v):
            grids.update(grids_at(adj, a))
        per_line = Counter()
        all_lines = set()
        for x in range(v):
            for y in adj[x]:
                (z,) = adj[x] & adj[y]
                all_lines.add(frozenset((x, y, z)))
        for H in grids:
            for L in lines_of(H, adj):
                per_line[L] += 1
        hist = Counter(per_line[L] for L in all_lines)
        bad = sum(c for g, c in hist.items() if (g - (k // 2 - 1)) % 2)
        print(f"{name}: v={v} k={k} lines={len(all_lines)} grids={len(grids)} "
              f"grids-per-line histogram={dict(sorted(hist.items()))} parity failures={bad}")


if __name__ == "__main__":
    main()
