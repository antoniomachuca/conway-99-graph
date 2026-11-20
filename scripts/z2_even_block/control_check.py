"""Positive controls for local_cnf.py (prompt 31 §2).  EXPLORED.

  python3 -I control_check.py Q0_CTL.pkl GRAPH INV E F FAMILIES [--k14]

Builds the families of local_cnf.py at the control's m, with the control's own kind-2 values on
every edge-pair through E and through F, puts the control's X into every X variable (auxiliary
variables take the values of their definitions) and evaluates every clause.  Prints the
violated clauses by tag.  INV is the index of the involution among those of GRAPH in the cache,
or "all", or "lo:hi" (a range).  E F = auto: E of minimal positive K-degree, F its smallest
K-neighbour; the family arguments e and f are written E and F.  --k14 also adds the k = 14 form of G3 (each far vertex avoiding E_i, E_j sees exactly
one cell), which must fail at m = 11.
"""
import os
import pickle
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from local_cnf import Builder  # noqa: E402


def control_val(B, c):
    """X values of the control on the orbit variables; checks t-invariance and X(v, tv) = 0."""
    idx, X = c["idx"], c["X"]
    cf = [idx[f] for f in B.far]
    val = {}
    bad = 0
    for v in range(B.n):
        if X[cf[v]][cf[B.tf[v]]]:
            bad += 1
        for w in range(v + 1, B.n):
            if w == B.tf[v]:
                continue
            var = B.xv[(v, w)]
            bit = bool(X[cf[v]][cf[w]])
            if val.setdefault(var, bit) != bit:
                bad += 1
    return val, bad


def kspec_of(c, e, f):
    K = {tuple(sorted(p)) for p in c["K"]}
    toks = []
    for i in (e, f):
        for g in range(c["m"]):
            if g == i or (i == f and g == e):
                continue
            p = tuple(sorted((i, g)))
            toks.append(("" if p in K else "!") + f"{p[0]}-{p[1]}")
    return ",".join(toks)


def auto_ef(c):
    deg = {}
    for p in c["K"]:
        for i in p:
            deg[i] = deg.get(i, 0) + 1
    e = min(deg, key=lambda i: (deg[i], i))
    f = min(j for p in c["K"] if e in p for j in p if j != e)
    return e, f


def run(c, e, f, fams, k14):
    sub = {"E": str(e), "F": str(f)}
    fams = ",".join(":".join([p[0]] + [sub.get(a, a) for a in p[1:]])
                    for p in (fam.split(":") for fam in fams.split(",")))
    B0 = Builder(c["m"])
    val, bad = control_val(B0, c)
    B = Builder(c["m"], val=val)
    B.build(fams)
    ks = kspec_of(c, e, f)
    B.kspec(ks)
    if k14:
        B.k = 14
        B.grid(e, f, g3=True)
    fam = {}
    for tag, n in B.viol.items():
        fam[tag.split()[0]] = fam.get(tag.split()[0], 0) + n
    return bad, ks, B.nv, fam, sorted(B.viol.items())[:5]


def main():
    path, graph, inv, e, f, fams = sys.argv[1:7]
    k14 = "--k14" in sys.argv
    C = [c for c in pickle.load(open(path, "rb")) if c["graph"] == graph]
    if inv == "all":
        pick = range(len(C))
    elif ":" in inv:
        lo, hi = map(int, inv.split(":"))
        pick = range(lo, min(hi, len(C)))
    else:
        pick = [int(inv)]
    for i in pick:
        ei, fi = auto_ef(C[i]) if e == "auto" else (int(e), int(f))
        bad, ks, nv, fam, ex = run(C[i], ei, fi, fams, k14)
        print(f"{graph} inv {i} m={C[i]['m']} E={ei} F={fi} kspec={ks} vars={nv} "
              f"flip/tv mismatches={bad} violations={fam or 0} {ex if ex else ''}")


if __name__ == "__main__":
    main()
