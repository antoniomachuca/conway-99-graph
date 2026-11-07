"""H2: bare transversal triangles of Gamma3 and Gamma4 at the triangles with b > 0 (EXPLORED, 2026-11-06).

  python3 -I -B h2_bare_prisms.py [Gamma3|Gamma4 ...]

For each graph (default: both), each triangle D = {A, B, C} with b(D) > 0 in the h1 table
(triangles.jsonl), enumerate the transversal triangles {P, Q, R} (P in X_A, Q in X_B, R in X_C,
pairwise adjacent, X_V = N(V) minus D) and classify them as grid or bare by two methods:
  method A: {Pbar, Qbar, Rbar} is a triangle (grid);
  method B: blocks of link lines at D; T' is grid iff the block of {A, P, Pbar} has exactly one
            link line at A.  Link lines at different vertices of D are joined when a non-D vertex
            of one is adjacent to a non-D vertex of the other; lines at the same vertex are not
            joined directly (literal reading of the spec).
Asserts: #bare(D) = b(D), #grid(D) = 2 delta(D), A and B agree, the three link lines of T' lie in
one block, every table value of a line or of T' equals rook_count.  For each bare T' the record
holds s(T'), delta, b, pattern (table), the K-degrees of its three lines, and the orbit data of
Stab(D) on the bare transversals of D.  Writes
/Users/antoniomachuca/conway_scratch/triangle_prop_p48/h2/bare.jsonl and prints a summary.
"""
import json
import os
import pickle
import sys
from collections import Counter, deque
from itertools import combinations

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
LETTER = os.path.join(REPO, "scripts", "z2_letter_matchings")
sys.path.insert(0, LETTER)
from tri_screen import CACHE, rook_count  # noqa: E402
from aut_lines import load_group  # noqa: E402

TABLE = "/Users/antoniomachuca/conway_scratch/triangle_prop_p48/h1/triangles.jsonl"
OUTDIR = "/Users/antoniomachuca/conway_scratch/triangle_prop_p48/h2"
FILES = {"Gamma3": "gamma3_aut864", "Gamma4": "gamma4_aut3888"}
EXPECT_B_POS = {"Gamma3": 432, "Gamma4": 216}


def load_table():
    table = {}
    for line in open(TABLE):
        r = json.loads(line)
        table[(r["graph"], tuple(sorted(r["tri"])))] = r
    return table


def lookup(table, graph, tri):
    r = table[(graph, tuple(sorted(tri)))]
    return r


def main():
    graphs = sys.argv[1:] or list(FILES)
    for g in graphs:
        assert g in FILES, g
    os.makedirs(OUTDIR, exist_ok=True)
    table = load_table()
    out = open(os.path.join(OUTDIR, "bare.jsonl"), "w")
    for gname in graphs:
        adj, res, info = pickle.load(open(os.path.join(CACHE, f"inv_{gname}.pkl"), "rb"))
        adj = [set(int(v) for v in s) for s in adj]
        n = len(adj)
        assert n == 243 and all(len(s) == 22 for s in adj)
        Adj = np.zeros((n, n), dtype=np.int64)
        for u in range(n):
            for v in adj[u]:
                Adj[u, v] = 1
        assert (Adj == Adj.T).all() and not np.diag(Adj).any()
        assert (Adj @ Adj + Adj - 20 * np.eye(n, dtype=np.int64) == 2).all()
        G = load_group(FILES[gname], adj)
        print(f"== {gname}: n={n}, |Aut| = {len(G)}")

        bpos = sorted(r["tri"] for (gg, _), r in table.items() if gg == gname and r["b"] > 0)
        assert len(bpos) == EXPECT_B_POS[gname], len(bpos)
        print(f"triangles with b > 0: {len(bpos)}")

        total_bare = 0
        c_sb = Counter()
        c_kdeg = Counter()
        c_orbit = Counter()
        c_swap = Counter()
        disagree = 0
        for D in bpos:
            A, B, C = D
            Dset = set(D)
            rD = table[(gname, tuple(D))]
            bD, deltaD = rD["b"], rD["delta"]
            X = {V: adj[V] - Dset for V in D}
            pbar = {}
            for V in D:
                pbar[V] = {}
                for P in X[V]:
                    s = adj[P] & X[V]
                    assert len(s) == 1, (D, V, P)
                    (pbar[V][P],) = s

            # link lines: nodes (V, frozenset of the two non-D vertices)
            nodes = []
            node_of = {}
            for V in D:
                for P in sorted(X[V]):
                    pair = frozenset((P, pbar[V][P]))
                    key = (V, pair)
                    if key not in node_of:
                        node_of[key] = len(nodes)
                        nodes.append(key)
                assert sum(1 for nd in nodes if nd[0] == V) == 10
            nn = len(nodes)
            nbr = [[] for _ in range(nn)]
            for i in range(nn):
                for j in range(i + 1, nn):
                    if nodes[i][0] == nodes[j][0]:
                        continue
                    if any(v in adj[u] for u in nodes[i][1] for v in nodes[j][1]):
                        nbr[i].append(j)
                        nbr[j].append(i)
            block = [-1] * nn
            nb = 0
            for i in range(nn):
                if block[i] >= 0:
                    continue
                block[i] = nb
                dq = deque([i])
                while dq:
                    x = dq.popleft()
                    for y in nbr[x]:
                        if block[y] < 0:
                            block[y] = nb
                            dq.append(y)
                nb += 1

            def line_node(V, P):
                return node_of[(V, frozenset((P, pbar[V][P])))]

            trans = []
            ngrid = 0
            for P in X[A]:
                for Q in adj[P] & X[B]:
                    for R in (adj[P] & adj[Q]) & X[C]:
                        Pb, Qb, Rb = pbar[A][P], pbar[B][Q], pbar[C][R]
                        gridA = (Qb in adj[Pb]) and (Rb in adj[Pb]) and (Rb in adj[Qb])
                        nA, nBq, nC = line_node(A, P), line_node(B, Q), line_node(C, R)
                        assert block[nA] == block[nBq] == block[nC], (D, P, Q, R)
                        s = sum(1 for m in range(nn) if block[m] == block[nA] and nodes[m][0] == A)
                        gridB = (s == 1)
                        if gridA != gridB:
                            disagree += 1
                        if gridA:
                            ngrid += 1
                        else:
                            trans.append((P, Q, R, s))
            assert len(trans) == bD, (D, len(trans), bD)
            assert ngrid == 2 * deltaD, (D, ngrid, deltaD)
            total_bare += len(trans)

            # automorphisms
            Dl = set(D)
            stab = [g for g in G if {g[A], g[B], g[C]} == Dl]
            fix_swap = {}
            for V in D:
                others = [W for W in D if W != V]
                fix_swap[V] = any(g[V] == V and g[others[0]] == others[1] for g in stab)
                c_swap[fix_swap[V]] += 1
            flags = [fix_swap[A], fix_swap[B], fix_swap[C]]

            bare_key = {frozenset((P, Q, R)): (P, Q, R, s) for (P, Q, R, s) in trans}
            seen = set()
            orbit_sizes = []
            orbit_of = {}
            for key in bare_key:
                if key in seen:
                    continue
                orb = set()
                for g in stab:
                    img = frozenset(g[v] for v in key)
                    assert img in bare_key, (D, key)
                    orb.add(img)
                seen |= orb
                orbit_sizes.append(len(orb))
                for k2 in orb:
                    orbit_of[k2] = len(orbit_sizes) - 1
            orbit_sizes_sorted = sorted(orbit_sizes)
            c_orbit[(len(stab), tuple(orbit_sizes_sorted))] += 1

            for (P, Q, R, s) in trans:
                tri = frozenset((P, Q, R))
                rec_t = lookup(table, gname, (P, Q, R))
                dT = rook_count(adj, P, Q, R)
                assert dT == rec_t["delta"], (D, P, Q, R)
                kd = []
                for V, W in ((A, P), (B, Q), (C, R)):
                    line = (V, W, pbar[V][W])
                    rl = lookup(table, gname, line)
                    rc = rook_count(adj, V, W, pbar[V][W])
                    assert rc == rl["delta"], (D, line)
                    kd.append(rl["delta"])
                kd_sorted = sorted(kd)
                c_sb[(s, dT, rec_t["b"], tuple(rec_t["pattern"]))] += 1
                c_kdeg[tuple(kd_sorted)] += 1
                rec = {
                    "graph": gname,
                    "D": list(D),
                    "Tprime": [P, Q, R],
                    "s": s,
                    "delta": dT,
                    "b": rec_t["b"],
                    "pattern": rec_t["pattern"],
                    "kdeg": kd,
                    "kdeg_sorted": kd_sorted,
                    "stab_order": len(stab),
                    "orbit_size": orbit_sizes[orbit_of[tri]],
                    "orbit_sizes_D": orbit_sizes_sorted,
                    "fix_swap_at_D_vertices": flags,
                }
                out.write(json.dumps(rec) + "\n")

        out.flush()
        assert disagree == 0
        print(f"bare T' total: {total_bare}")
        print("Counter (s, delta, b, pattern) over bare T':")
        for k, v in sorted(c_sb.items()):
            print("  ", k, v)
        print("Counter sorted K-degree triple over bare T':")
        for k, v in sorted(c_kdeg.items()):
            print("  ", k, v)
        print("Counter (|Stab(D)|, orbit sizes) over triangles D with b > 0:")
        for k, v in sorted(c_orbit.items()):
            print("  ", k, v)
        print("Counter of 'some g fixes V and swaps the other two' over (D, V), V in D:")
        for k, v in sorted(c_swap.items()):
            print("  ", k, v)
        print("method A/B grid disagreements: 0")
    out.close()


if __name__ == "__main__":
    main()
