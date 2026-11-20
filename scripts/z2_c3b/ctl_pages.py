#!/usr/bin/env python3
"""Extract control instances (m = 11) for C3b audit.

Spec: h3_audit (H3, auditor)
Data: ~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl
"""
import argparse
import json
import os
import pickle
import sys
from collections import Counter
from typing import Dict, List, Tuple


def get_canonical_W(n: int) -> Tuple[List[Tuple[int, int]], Dict[Tuple[int, int], int]]:
    W = [(i, j) for i in range(n) for j in range(i + 1, n) if j != i ^ 1]
    W_map = {pair: idx for idx, pair in enumerate(W)}
    return W, W_map


def main() -> None:
    parser = argparse.ArgumentParser(description="Extract control instances from q0_ctl.pkl")
    parser.add_argument("--cache", type=str,
                        default=os.path.expanduser("~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"),
                        help="Path to q0_ctl.pkl")
    parser.add_argument("--out", type=str,
                        default=os.path.expanduser("~/conway_scratch/c3b_20261104/h3_audit/ctl_pages.jsonl"),
                        help="Output JSONL path")
    args = parser.parse_args()

    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)

    print(f"Loading cache: {args.cache} ...", flush=True)
    with open(args.cache, "rb") as f:
        C = pickle.load(f)

    n_canon = 20  # 2 * 11 - 2
    W_canon, W_canon_map = get_canonical_W(n_canon)
    num_W = len(W_canon)

    total_extracted = 0
    family_counts: Counter[str] = Counter()

    with open(args.out, "w") as out_f:
        for ci, c in enumerate(C):
            g, m = c["graph"], c["m"]
            if m != 11:
                continue

            NE = c["NE"]
            for e in range(m):
                p = 2 * e
                P = [x for x in range(2 * m) if x // 2 != e]
                pos = {x: i for i, x in enumerate(P)}

                W_ctl = [v for v, (x, y) in enumerate(NE) if x // 2 != e and y // 2 != e]
                if not W_ctl:
                    continue

                # Relabel mu and nu
                # pos preserves twin involution: pos[x ^ 1] = pos[x] ^ 1
                mu_canon = [pos[c["mu"][p][P[i]]] for i in range(n_canon)]
                nu_canon = [pos[c["nu"][p][P[i]]] for i in range(n_canon)]

                # Build Phi_canon on canonical W
                Phi_canon: Dict[int, List[int]] = {}
                for v in W_ctl:
                    x, y = NE[v]
                    w = W_canon_map[(pos[x], pos[y])]
                    Phi_canon[w] = [pos[pt] for pt in c["phi"][p][v]]

                # Build pages: list of n lists of w indices
                pages: List[List[int]] = [[] for _ in range(n_canon)]
                for w in range(num_W):
                    for canon_x in Phi_canon[w]:
                        pages[canon_x].append(w)

                for canon_x in range(n_canon):
                    pages[canon_x].sort()

                record = {
                    "id": total_extracted,
                    "graph": g,
                    "entry_idx": ci,
                    "e": e,
                    "p": p,
                    "m": 11,
                    "mu": mu_canon,
                    "nu": nu_canon,
                    "pages": pages,
                }
                out_f.write(json.dumps(record) + "\n")
                total_extracted += 1
                family_counts[g] += 1

    print(f"Total control instances extracted: {total_extracted}", flush=True)
    print("Breakdown by graph family:", dict(family_counts), flush=True)
    print(f"Written to: {args.out}", flush=True)


if __name__ == "__main__":
    main()
