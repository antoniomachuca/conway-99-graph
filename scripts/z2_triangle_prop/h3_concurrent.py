"""H3 concurrency screen (prompt 48, lead 2, C-L2b), 2026-11-06. Mechanical; no interpretation.

  python3 -I -B h3_concurrent.py <graph>   one graph; appends one counters record to OUT/concurrent.jsonl
  python3 -I -B h3_concurrent.py merge     print the counters of concurrent.jsonl (redirect to OUT/concurrent.out)

For every triangle D of the graph (each once, lexicographic order), every vertex V of D and every link
line l of D at V (l = {V, x, y}): s_D(l) = s of the block containing l in the block structure of D,
and s_l(D) = s of the block containing D in the block structure of l (D is a link line of l at V).
Block structures are computed by method B (sets and union-find). Method A (numpy) is rechecked on the
first 50 triangles: the lines, the pattern and delta must agree with method B.
"""
import json
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from h3_anchor_lines import GRAPHS, OUT, Graph  # noqa: E402

JSONL = os.path.join(OUT, "concurrent.jsonl")


def load_jsonl():
    if not os.path.exists(JSONL):
        return []
    with open(JSONL) as f:
        return [json.loads(x) for x in f if x.strip()]


def report(r):
    out = [f"graph {r['graph']}: triangles {r['triangles']}, (triangle, vertex, link line) entries {r['entries']}"]
    out.append("  (s_D(l), s_l(D)) -> count")
    for key in sorted(r["counter"], key=lambda s: tuple(int(x) for x in s.split(","))):
        out.append(f"    ({key}) -> {r['counter'][key]}")
    out.append(f"  pairs with s_D(l) != s_l(D): {r['mismatch_s']}")
    out.append(f"  pairs with [s_D(l)==1] != [s_l(D)==1]: {r['mismatch_s1']}")
    out.append(f"  method A recheck on first {r['recheck_first50']} triangles: agree {r['recheck_agree']}, "
               f"disagree {r['recheck_disagree']}")
    return out


def run(name):
    if any(r["graph"] == name for r in load_jsonl()):
        raise SystemExit(f"counters for {name} already present in concurrent.jsonl")
    G = Graph(name)
    n, adj = G.n, G.adj
    tris = sorted((A, B, C) for A in range(n) for B in adj[A] if B > A
                  for C in adj[A] & adj[B] if C > B)
    assert len(tris) == n * G.k // 6
    memo = {}

    def blkB(D):
        key = frozenset(D)
        if key not in memo:
            memo[key] = G.block_B(tuple(sorted(D)))
        return memo[key]

    counter = Counter()
    entries = mism = mism1 = 0
    rec_n = rec_agree = rec_bad = 0
    for idx, D in enumerate(tris):
        lsD, patD, dD = blkB(D)
        if idx < 50:
            rec_n += 1
            if G.block_A(D) == (lsD, patD, dD):
                rec_agree += 1
            else:
                rec_bad += 1
        for V in D:
            for L in [L for L in lsD if V in L]:
                sDl = lsD[L]
                lsl, _, _ = blkB(tuple(sorted(L)))
                assert frozenset(D) in lsl
                slD = lsl[frozenset(D)]
                counter[(sDl, slD)] += 1
                entries += 1
                mism += int(sDl != slD)
                mism1 += int((sDl == 1) != (slD == 1))
    rec = dict(graph=name, triangles=len(tris), entries=entries,
               counter={f"{x},{y}": c for (x, y), c in counter.items()},
               mismatch_s=mism, mismatch_s1=mism1, recheck_first50=rec_n,
               recheck_agree=rec_agree, recheck_disagree=rec_bad)
    os.makedirs(OUT, exist_ok=True)
    with open(JSONL, "a") as f:
        f.write(json.dumps(rec, sort_keys=True) + "\n")
    print("\n".join(report(rec)))


def merge():
    recs = load_jsonl()
    lines = []
    for g in GRAPHS:
        for r in recs:
            if r["graph"] == g:
                lines.extend(report(r))
    print("\n".join(lines))


if __name__ == "__main__":
    if sys.argv[1:] == ["merge"]:
        merge()
    else:
        assert sys.argv[1] in GRAPHS, sys.argv[1]
        run(sys.argv[1])
