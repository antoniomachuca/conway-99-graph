"""Mod-4 consistency of one one-anchor option system.  EXPLORED tool.

  python3 -I mod4.py selftest
  python3 -I mod4.py CLASS_INDEX

Builds the same one-anchor system as intstep.py (`class CLASSES  IDX  0`) and asks whether
A x ≡ b (mod 4) has a solution x with coordinates in Z/4Z.  Coordinates are not required to
lie in {0, 1}.  A failure is an obstruction for the 0-1 system.  A solution is not a 0-1 point.

The elimination clears units of Z/4Z, then turns each remaining even row into a condition
mod 2.  An all-zero row whose right-hand side is 2 (mod 4) is a direct obstruction.
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import optsys as osy  # noqa: E402
from intstep import block_type, global_star  # noqa: E402

CLASSES = os.path.expanduser(
    "~/conway_scratch/even_block_20261030/intstep/classes_n5c.json")


def pack(cols, vals):
    acc = {}
    for c, v in zip(cols, vals):
        t = acc.get(c, 0) + int(v)
        acc[c] = t
    return {c: v % 4 for c, v in acc.items() if v % 4}


def gf2_solve(eqs):
    """Particular solution of a GF(2) system.  eqs are (dict col->0/1, rhs).  None if inconsistent."""
    piv = {}
    for rel, rhs in eqs:
        cur = 0
        for c, v in rel.items():
            if v & 1:
                cur |= 1 << c
        cr = rhs & 1
        while cur:
            pb = (cur & -cur).bit_length() - 1
            if pb in piv:
                pv, pr = piv[pb]
                cur ^= pv
                cr ^= pr
            else:
                piv[pb] = (cur, cr)
                break
        if cur == 0 and cr == 1:
            return None, len(piv)
    x = {}
    for pb in sorted(piv, reverse=True):
        cur, cr = piv[pb]
        s = cr
        rr = cur ^ (1 << pb)
        while rr:
            b = (rr & -rr).bit_length() - 1
            rr ^= 1 << b
            s ^= x.get(b, 0)
        x[pb] = s
    return x, len(piv)


def solve_mod4(raw_rows, rhs):
    """raw_rows: list of dicts col -> coeff.  rhs: list of ints.

    Returns a record.  On success, record['x'] is a dict col -> value in 0..3.
    """
    m = len(rhs)
    rows = [dict(r) for r in raw_rows]
    b = [int(v) % 4 for v in rhs]
    pivots = {}

    def sub(j, i, s):
        s %= 4
        if s == 0:
            return
        for c, v in rows[i].items():
            t = (rows[j].get(c, 0) - s * v) % 4
            if t:
                rows[j][c] = t
            else:
                rows[j].pop(c, None)
        b[j] = (b[j] - s * b[i]) % 4

    def scale(i, s):
        s %= 4
        if s == 1:
            return
        rows[i] = {c: (v * s) % 4 for c, v in rows[i].items()}
        b[i] = (b[i] * s) % 4

    for i in range(m):
        while True:
            hits = [c for c in rows[i] if c in pivots and pivots[c] != i and rows[i][c]]
            if not hits:
                break
            for c in hits:
                sub(i, pivots[c], rows[i][c])
        odd = [c for c, v in rows[i].items() if v & 1]
        if not odd:
            continue
        c = min(odd)
        scale(i, pow(int(rows[i][c]), -1, 4))
        pivots[c] = i
        for j in range(m):
            if j != i and rows[j].get(c, 0):
                sub(j, i, rows[j][c])

    mod2 = []
    n_even = 0
    n_zero = 0
    for i in range(m):
        if any(v & 1 for v in rows[i].values()):
            rel = {c: 1 for c, v in rows[i].items() if v & 1}
            mod2.append((rel, b[i] & 1))
            continue
        n_even += 1
        if not rows[i]:
            n_zero += 1
            if b[i] % 4 != 0:
                return {"verdict": "inconsistent", "reason": "zero row",
                        "rhs_mod4": b[i], "unit_pivots": len(pivots),
                        "even_rows": n_even, "zero_rows": n_zero}
            continue
        if b[i] & 1:
            return {"verdict": "inconsistent", "reason": "even row, odd rhs",
                    "rhs_mod4": b[i], "unit_pivots": len(pivots),
                    "even_rows": n_even, "support": len(rows[i])}
        rel = {c: 1 for c, v in rows[i].items() if (v // 2) & 1}
        mod2.append((rel, (b[i] // 2) & 1))

    y, rank2 = gf2_solve(mod2)
    if y is None:
        return {"verdict": "inconsistent", "reason": "mod-2 lift",
                "unit_pivots": len(pivots), "even_rows": n_even,
                "zero_rows": n_zero, "mod2_equations": len(mod2)}

    x = dict(y)
    for c, i in pivots.items():
        s = b[i]
        for j, v in rows[i].items():
            if j != c:
                s -= v * x.get(j, 0)
        x[c] = s % 4
    # drop explicit zeros
    x = {c: v for c, v in x.items() if v % 4}
    hist = [0, 0, 0, 0]
    # histogram needs nvars; caller fills it
    return {"verdict": "consistent", "x": x, "unit_pivots": len(pivots),
            "even_rows": n_even, "zero_rows": n_zero, "mod2_rank": rank2,
            "mod2_equations": len(mod2)}


def check_mod4(raw_cols, rhs, x):
    bad = []
    for i, cols in enumerate(raw_cols):
        s = sum(v * x.get(c, 0) for c, v in cols)
        if (s - rhs[i]) % 4 != 0:
            bad.append(i)
    return bad


def plain_selftest():
    specs = [
        ("unit", [([0], [1])], [1], "consistent"),
        ("two_x_eq_1", [([0], [2])], [1], "inconsistent"),
        ("x_eq_1_and_2x_eq_0", [([0], [1]), ([0], [2])], [1, 0], "inconsistent"),
        ("x_eq_1_and_2x_eq_2", [([0], [1]), ([0], [2])], [1, 2], "consistent"),
        ("two_x_eq_2", [([0], [2])], [2], "consistent"),
        ("zero_eq_2", [([], [])], [2], "inconsistent"),
        ("c4_style_neg", [([0, 1], [1, 1])], [-1], "consistent"),
    ]
    good = True
    for name, pairs, rhs, expect in specs:
        raw = [pack(c, v) for c, v in pairs]
        rec = solve_mod4(raw, rhs)
        ok = rec["verdict"] == expect
        if ok and expect == "consistent":
            bad = check_mod4([list(zip(c, v)) for c, v in pairs], rhs, rec["x"])
            ok = not bad
            print(f"selftest {name}: {'ok' if ok else 'FAIL'} x={rec['x']} bad={bad}")
        else:
            print(f"selftest {name}: {'ok' if ok else 'FAIL'} {rec.get('verdict')} {rec.get('reason')}")
        good = good and ok
    print("selftest", "PASS" if good else "FAIL")
    return 0 if good else 1


def anchor_stats(mu, nu, free, kedges):
    pts = []
    for s in list(kedges) + list(free):
        pts.extend((2 * s, 2 * s + 1))
    pairs = set()
    for z in pts:
        if mu[z] == nu[z]:
            pairs.add(tuple(sorted((z, mu[z]))))
    kappa = len(kedges)
    f = len(pairs) - kappa
    n_w = 2 * (7 - 1) - (2 * kappa + 2 * f)
    return {"kappa": kappa, "f_e": f, "N_W": n_w,
            "N_W_mod4": n_w % 4, "two_f_mod4": (2 * f) % 4,
            "law": n_w % 4 == (2 * f) % 4}


def build_class(idx):
    cls = json.load(open(CLASSES))["classes"][idx]
    free = [2, 3, 4, 5, 6]
    kedges = [1]
    mu, nu = global_star(cls["mu"], cls["nu"], kedges, free)
    an = osy.Anchor(7, 0, mu, nu, (1,), True)
    rows, _, _ = osy.build(7, 14, [an], links=False)
    raw = [pack(rows.cols[i], rows.vals[i]) for i in range(len(rows.fam))]
    return cls, mu, nu, free, kedges, rows, raw


def main():
    if sys.argv[1] == "selftest":
        sys.exit(plain_selftest())
    idx = int(sys.argv[1])
    t0 = time.time()
    cls, mu, nu, free, kedges, rows, raw = build_class(idx)
    t1 = time.time()
    rec = solve_mod4(raw, rows.rhs)
    t2 = time.time()
    x = rec.pop("x", None)
    out = {
        "class": idx,
        "orbit": cls["orbit"],
        "type0": block_type(mu, nu, free),
        "star": anchor_stats(mu, nu, free, kedges),
        "vars": rows.nvar,
        "rows": len(rows.fam),
        "build_s": round(t1 - t0, 2),
        "solve_s": round(t2 - t1, 2),
    }
    out.update(rec)
    if x is not None:
        bad = check_mod4(
            [list(zip(rows.cols[i], rows.vals[i])) for i in range(len(rows.fam))],
            rows.rhs, x)
        hist = [0, 0, 0, 0]
        for v in x.values():
            hist[v % 4] += 1
        hist[0] += rows.nvar - sum(hist)
        out["checked_bad_rows"] = len(bad)
        out["value_hist_0_1_2_3"] = hist
        out["nonzero"] = sum(hist[1:])
        exact_bad = 0
        for i in range(len(rows.fam)):
            s = sum(v * x.get(c, 0) for c, v in zip(rows.cols[i], rows.vals[i]))
            if s != rows.rhs[i]:
                exact_bad += 1
        out["exact_integer_violations"] = exact_bad
    out_dir = os.path.expanduser(
        "~/conway_scratch/even_block_20261030/intstep/mod4")
    os.makedirs(out_dir, exist_ok=True)
    path = os.path.join(out_dir, f"c{idx:03d}.json")
    with open(path, "w") as fh:
        json.dump(out, fh, indent=1)
    print(json.dumps(out), flush=True)


if __name__ == "__main__":
    main()
