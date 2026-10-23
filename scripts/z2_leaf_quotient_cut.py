"""Append the quotient system to an hZ2 residual CNF as a redundant cut (probe).

The residual CNFs of Conway/Z2CNF.lean (cnfZ2, cnfZ2b and the level-3 leaves built from
them) use xvar y z = 1 + 84 min(y, z) + max(y, z) for the far-far entry X(y, z).  The quotient
CNF of scripts/z2_quotient_cnf.py uses P, B, s per unordered orbit pair o < w.  This script
shifts the quotient variables past the residual ones and links them:

    P(o, w) <-> x(r_o, r_w) & x(r_o, flip r_w)
    B(o, w) <-> x(r_o, r_w) xor x(r_o, flip r_w)
    s(o, w) <-> x(r_o, r_w)

with r_o = repTab[o] (Conway/Z2Quotient.lean).  Q = 2P + B and S = B (2s - 1) are then
`Q X` and `Sg X` of that file, so by `quotient_forward` (PROVED, choice-free) every
flip-invariant Conway residual satisfies the added clauses: the cut is sound.  This Python
script is not the Lean export; a solver verdict on its output is EXPLORED.

Usage: python3 z2_leaf_quotient_cut.py LEAF.cnf QUOTIENT.cnf QUOTIENT.cnf.map.json OUT.cnf
"""
import json
import sys

NE_PAIRS = [(a, b) for a in range(14) for b in range(14) if a < b and a // 2 != b // 2]
REP_TAB = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
           44, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81]
IDX = {pq: i for i, pq in enumerate(NE_PAIRS)}


def flip84(y):
    p, q = NE_PAIRS[y]
    return IDX[tuple(sorted((p ^ 1, q ^ 1)))]


def xvar(y, z):
    return 1 + min(y, z) * 84 + max(y, z)


def main(leaf, qcnf, qmap, out):
    with open(leaf) as f:
        hdr = f.readline().split()
        assert hdr[:2] == ["p", "cnf"], hdr
        nv, nc = int(hdr[2]), int(hdr[3])
    assert nv >= 7056
    vm = json.load(open(qmap))
    with open(qcnf) as f:
        qh = f.readline().split()
        qv, qc = int(qh[2]), int(qh[3])
        qlines = f.readlines()
    sh = lambda l: l + nv if l > 0 else l - nv
    link = []
    for key in vm["P"]:
        o, w = map(int, key.split(","))
        r, rw = REP_TAB[o], REP_TAB[w]
        x1, x2 = xvar(r, rw), xvar(r, flip84(rw))
        P, B, s = sh(vm["P"][key]), sh(vm["B"][key]), sh(vm["s"][key])
        link += [[-P, x1], [-P, x2], [P, -x1, -x2],
                 [-B, x1, x2], [-B, -x1, -x2], [B, -x1, x2], [B, x1, -x2],
                 [-s, x1], [s, -x1]]
    with open(out, "w") as dst, open(leaf) as src:
        src.readline()
        dst.write(f"p cnf {nv + qv} {nc + qc + len(link)}\n")
        for line in src:
            dst.write(line)
        for line in qlines:
            lits = [int(t) for t in line.split()]
            assert lits[-1] == 0
            dst.write(" ".join(str(sh(l)) for l in lits[:-1]) + " 0\n")
        for c in link:
            dst.write(" ".join(map(str, c)) + " 0\n")
    print(f"{out}: vars {nv} + {qv}, clauses {nc} + {qc} + {len(link)} link")


if __name__ == "__main__":
    main(*sys.argv[1:5])
