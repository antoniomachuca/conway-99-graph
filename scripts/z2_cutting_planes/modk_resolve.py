"""Insert the cheap mod-3 and mod-4 cuts and re-solve the LP.  EXPLORED.

The target batch scored these cuts and did not add them.  The cut is
floor(alpha/k) x <= floor(beta/k) on one row or on a sum of two rows.

  python3 -I modk_resolve.py 0 181 153 141

A cut with every floor coefficient 0 and a negative degree is an exact
refutation of the equalities (0 <= negative).  A HiGHS status of 2 is only
numerical until that shape, or another exact check, is present.
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib  # noqa: E402

OUT = os.path.join(lib.OUT, "modk")


def _sanity():
    """3x = 1 gives the cut x <= 0, violated at x = 1/3."""
    coeff, degree = lib.cg_floor({0: 3}, 1, 3)
    if coeff != {0: 1} or degree != 0:
        raise SystemExit(f"cg_floor sanity failed: {coeff} {degree}")


def _exact_zero(rows, cut):
    """Re-aggregate the named rows and accept only 0 <= negative."""
    acc = {}
    rhs = 0
    for i in cut["rows"]:
        row, b = lib.agg_row(rows, i)
        rhs += b
        for c, v in row.items():
            acc[c] = acc.get(c, 0) + v
    acc = {c: v for c, v in acc.items() if v}
    coeff, degree = lib.cg_floor(acc, rhs, cut["k"])
    if coeff or degree >= 0:
        return None
    return {"rows": list(cut["rows"]), "k": cut["k"], "degree": degree, "verified": True}


def one(idx):
    rows, meta = lib.build_star(idx, "class")
    st, dt, res = lib.lp_solve(rows, [], tlim=180)
    rec = {
        "class": idx,
        "f_e": meta["f_e"],
        "type0": meta["type0"],
        "twisted": meta["twisted"],
        "lp_status": st,
        "lp_s": round(dt, 2),
    }
    if st != 0 or res.x is None:
        rec["verdict"] = "no LP vertex"
        return rec
    cuts = []
    sweeps = []
    exact = []
    for k in (3, 4):
        got = lib.modk_pair_cuts(rows, res.x, k)
        shown = []
        for c in got["cuts"]:
            viol = sum(v * float(res.x[j]) for j, v in c["coeff"].items()) - c["cut_degree"]
            shown.append({
                "rows": c["rows"],
                "score": round(c["violation"], 6),
                "cut_viol": round(viol, 6),
                "nnz": len(c["coeff"]),
                "degree": c["cut_degree"],
            })
            if viol > 1e-6:
                cuts.append((c["coeff"], c["cut_degree"]))
            z = _exact_zero(rows, c)
            if z:
                exact.append(z)
        sweeps.append({
            "k": k,
            "n": len(got["cuts"]),
            "incomplete": got["incomplete"],
            "s": got["examined_s"],
            "cuts": shown,
        })
    rec["sweeps"] = sweeps
    rec["exact_zero"] = exact
    if exact:
        rec["verdict"] = "refuted (mod-k, 0 <= negative)"
        return rec
    if not cuts:
        rec["verdict"] = "no violated mod-k cut in the sweep"
        return rec
    st2, dt2, res2 = lib.lp_solve(rows, cuts, tlim=180)
    rec["cut_lp"] = {"status": st2, "s": round(dt2, 2), "n_cuts": len(cuts)}
    if st2 == 0 and res2.x is not None:
        rec["cut_lp"]["residual"] = lib.residual(rows, res2.x)
        rec["cut_lp"]["fractional"] = len(lib.classify(res2.x)[2])
        rec["verdict"] = "LP still feasible"
    elif st2 == 2:
        rec["verdict"] = "LP infeasible after mod-k cuts (numerical, no exact certificate)"
    else:
        rec["verdict"] = f"LP status {st2} after mod-k cuts"
    return rec


def main():
    _sanity()
    os.makedirs(OUT, exist_ok=True)
    idxs = [int(a) for a in sys.argv[1:]]
    for idx in idxs:
        rec = one(idx)
        path = os.path.join(OUT, f"c{idx:03d}.json")
        with open(path, "w") as fh:
            json.dump(rec, fh)
        print(json.dumps({k: v for k, v in rec.items() if k != "sweeps"}), flush=True)
        print(f"wrote {path}", flush=True)


if __name__ == "__main__":
    main()
