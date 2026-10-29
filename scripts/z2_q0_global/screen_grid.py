"""Screen of the 3x3-grid lemma (note 22, section 1) on the control graphs.

For an induced K3 x K3 subgraph H of an srg(v, k, 1, 2):
  (G1, k-general)  every vertex outside H has at most one neighbour in H;
  (G2, k-general)  sum over outside x of |N(x) & H| = 9 (k - 4);
  (G3, uses k=14)  every outside vertex has exactly one neighbour in H,
                   i.e. v - 9 = 9 (k - 4), i.e. k^2 - 18 k + 56 = 0, k in {4, 14}.
G1 and G2 must hold on every control; G3 must fail on the srg(243, 22, 1, 2) controls
(72 outside vertices with no neighbour in H) and holds trivially on Paley(9) (H = graph).

Run:  python3 -I screen_grid.py [CONTROL_DATA_DIR] [GRIDS_PER_GRAPH]
Status: EXPLORED (screen).
"""
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import z2_nontwin_controls as zc  # noqa: E402


def grids_at(adj, a):
    """Induced K3 x K3 subgraphs containing a, one per pair of triangles through a."""
    lines, seen = [], set()
    for b in adj[a]:
        if b in seen:
            continue
        (c,) = adj[a] & adj[b]
        seen |= {b, c}
        lines.append((b, c))
    out = []
    for i in range(len(lines)):
        for j in range(i + 1, len(lines)):
            R, C = lines[i], lines[j]
            g = {}
            for x in R:
                for y in C:
                    common = (adj[x] & adj[y]) - {a}
                    if len(common) != 1:
                        break
                    g[(x, y)] = next(iter(common))
            if len(g) != 4:
                continue
            H = [a, *R, *C, *g.values()]
            if len(set(H)) != 9:
                continue
            row = {a: 0, R[0]: 0, R[1]: 0, C[0]: 1, C[1]: 2}
            col = {a: 0, R[0]: 1, R[1]: 2, C[0]: 0, C[1]: 0}
            for (x, y), z in g.items():
                row[z] = row[y]
                col[z] = col[x]
            ok = all((u in adj[w]) == ((row[u] == row[w]) != (col[u] == col[w]))
                     for u in H for w in H if u != w)
            if ok:
                out.append(frozenset(H))
    return out


def main():
    d = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.dirname(HERE)),
                                                           "data", "controls")
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    graphs = [("Paley9", zc.paley9())] + [(n, zc.load_graph(d, s)[0]) for n, s in zc.GRAPHS]
    fails = Counter()
    for name, adj in graphs:
        v = len(adj)
        k = len(adj[0])
        assert zc.srg_params(adj) == ({k}, {1}, {2}), name
        grids = set()
        for a in range(v):
            grids.update(grids_at(adj, a))
        hist = Counter()
        for n, H in enumerate(sorted(grids, key=sorted)):
            if n >= limit:
                break
            hs = [len(adj[x] & H) for x in range(v) if x not in H]
            hist.update(hs)
            if max(hs, default=0) > 1:
                fails[f"{name} G1"] += 1
            if sum(hs) != 9 * (k - 4):
                fails[f"{name} G2"] += 1
            if hs and min(hs) != 1:
                fails[f"{name} G3"] += 1
        checked = min(len(grids), limit)
        print(f"{name}: v {v} k {k} grids {len(grids)} checked {checked} "
              f"h-histogram per grid {{h: count/grid}} "
              f"{ {h: c / checked for h, c in sorted(hist.items())} } "
              f"predicted h=0 count v-9-9(k-4) = {v - 9 - 9 * (k - 4)}", flush=True)
    print("failures", dict(fails))


if __name__ == "__main__":
    main()
