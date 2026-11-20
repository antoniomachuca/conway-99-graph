"""Cutting planes for the one-point option systems.  EXPLORED tool (prompt 36).

The rows are built by scripts/z2_even_block/optsys.py.  This file does not change them.

A {0,1/2} cut from equality rows i in S, plus tight upper bounds x_j <= 1 for j in P, is

    sum_j floor(alpha_j / 2) x_j  <=  floor(beta / 2)

where alpha x = beta is the sum of those rows, then alpha_j += 1 and beta += 1 for each j in P.
It is valid for every 0-1 point of the equalities.  If every alpha_j is even and beta is odd,
no integer point satisfies the equalities: the left side would be an integer and the right side
of alpha x = beta would not.  That is the certificate of the k3 control.

Search.  Multipliers are 0 or 1 on the original rows.  Odd support on columns with x* = 0 does
not increase the violation.  An odd coefficient on a column with x* = 1 is cleared by the tight
upper bound, which flips the right-hand side.  What remains is a linear functional on the row
space over GF(2).  Weight 0 in that space is settled by one elimination.  If the dimension is
at most 16, every violated cut of this family is enumerated.
"""
import hashlib
import os
import sys
import time

import numpy as np

EB = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "z2_even_block"))
sys.path.insert(0, EB)
import optsys as osy  # noqa: E402
import star_twist  # noqa: E402
from intstep import block_type, global_star  # noqa: E402
from mod4 import pack, solve_mod4  # noqa: E402

CLASSES5 = os.path.expanduser(
    "~/conway_scratch/even_block_20261030/intstep/classes_n5c.json")
CLASSES3 = os.path.expanduser(
    "~/conway_scratch/even_block_20261030/intstep/classes_n3.json")
OUT = os.path.expanduser("~/conway_scratch/cutting_planes_20261031")

TOL = 1e-7
ENUM_DIM = 16


def agg_row(rows, i):
    acc = {}
    for c, v in zip(rows.cols[i], rows.vals[i]):
        acc[c] = acc.get(c, 0) + int(v)
    return {c: v for c, v in acc.items() if v}, int(rows.rhs[i])


def integer_sum(rows, indices):
    acc = {}
    rhs = 0
    for i in indices:
        rhs += int(rows.rhs[i])
        for c, v in zip(rows.cols[i], rows.vals[i]):
            acc[c] = acc.get(c, 0) + int(v)
    return {c: v for c, v in acc.items() if v}, rhs


def families(rows, indices):
    fam = {}
    for i in indices:
        f = rows.fam[i].split(".")[-1]
        fam[f] = fam.get(f, 0) + 1
    return fam


def parity_ok(acc, rhs):
    """All coefficients even and the right-hand side odd: no integer solution of the equalities."""
    if rhs % 2 == 0:
        return False
    return all(v % 2 == 0 for v in acc.values())


def floor_cut(acc, rhs):
    return cg_floor(acc, rhs, 2)


def cg_floor(acc, rhs, k):
    """Chvátal–Gomory cut from multiplier 1/k on one aggregated equality.  x >= 0."""
    coeff = {j: v // k for j, v in acc.items() if v // k}
    return coeff, rhs // k


def dot_cut(coeff, degree, x):
    return sum(c * int(x[j]) for j, c in coeff.items()) - degree


def fingerprint(rows):
    h = hashlib.sha256()
    h.update(f"{rows.nvar}\n".encode())
    for i in range(len(rows.fam)):
        acc, rhs = agg_row(rows, i)
        body = ",".join(f"{c}:{v}" for c, v in sorted(acc.items()))
        h.update(f"{rows.fam[i]}|{rhs}|{body}\n".encode())
    return h.hexdigest()


def write_opb(rows, path):
    """Linear OPB, one equality per optsys row.  Variables x1..xN.

    The header carries #equal= and intsize= because RoundingSat's proof
    logger rejects the short header.  Each equality is two proof axioms,
    so #constraint= and #equal= are both the row count and their sum is 2m.
    """
    m = len(rows.fam)
    lines = []
    intsize = 1
    for i in range(m):
        acc, rhs = agg_row(rows, i)
        parts = [f"{v:+d} x{c + 1}" for c, v in sorted(acc.items())]
        if not parts:
            parts = ["+1 x1", "-1 x1"]
        lines.append(" ".join(parts) + f" = {rhs};")
        intsize = max(intsize, len(str(abs(rhs))))
        for v in acc.values():
            intsize = max(intsize, len(str(abs(v))))
    with open(path, "w") as fh:
        fh.write(f"* #variable= {rows.nvar} #constraint= {m} #equal= {m} intsize= {intsize}\n")
        fh.write("* rows of optsys.py, aggregated, in row order, no parity reduction\n")
        for line in lines:
            fh.write(line + "\n")


def parse_opb(path):
    """Return (nvars, list of (sorted (col, coeff), rhs)).  Cols are 0-based."""
    nvars = None
    rows = []
    for line in open(path):
        line = line.strip()
        if not line or line.startswith("*"):
            if line.startswith("* #variable="):
                nvars = int(line.split()[2])
            continue
        left, rhs_s = line[:-1].split("=")
        acc = {}
        tok = left.split()
        if tok == ["+0", "x1"] or tok == ["0", "x1"]:
            rows.append(([], int(rhs_s)))
            continue
        for i in range(0, len(tok), 2):
            coef = int(tok[i])
            var = tok[i + 1]
            if var.startswith("~"):
                raise ValueError("negated literal")
            col = int(var[1:]) - 1
            acc[col] = acc.get(col, 0) + coef
        items = tuple(sorted((c, v) for c, v in acc.items() if v))
        rows.append((items, int(rhs_s)))
    return nvars, rows


def opb_matches(rows, path):
    nvars, parsed = parse_opb(path)
    if nvars != rows.nvar or len(parsed) != len(rows.fam):
        return False, {"nvars": nvars, "parsed_rows": len(parsed), "optsys_rows": len(rows.fam)}
    bad = []
    for i in range(len(rows.fam)):
        acc, rhs = agg_row(rows, i)
        items = tuple(sorted(acc.items()))
        if parsed[i] != (items, rhs):
            bad.append(i)
            if len(bad) >= 5:
                break
    return not bad, {"mismatched_rows_shown": bad, "rows": len(rows.fam)}


def build_star(idx, kind):
    import json
    if kind == "k3":
        cls = json.load(open(CLASSES3))["classes"][idx]
        free, kedges = [4, 5, 6], [1, 2, 3]
        sat = (1, 2, 3)
    elif kind == "class":
        cls = json.load(open(CLASSES5))["classes"][idx]
        free, kedges = [2, 3, 4, 5, 6], [1]
        sat = (1,)
    else:
        raise ValueError(kind)
    mu, nu = global_star(cls["mu"], cls["nu"], kedges, free)
    an = osy.Anchor(7, 0, mu, nu, sat, True)
    rows, bases, nlinks = osy.build(7, 14, [an], links=False)
    st = star_twist.stats(cls) if kind == "class" else None
    meta = {
        "kind": kind,
        "class": idx,
        "orbit": cls["orbit"],
        "type0": block_type(mu, nu, free),
        "f_e": None if st is None else st["f"],
        "twisted": None if st is None else st["twisted"],
        "vars": rows.nvar,
        "rows": len(rows.fam),
        "links": nlinks,
        "options": len(an.opts),
        "empty_orbits": an.empty,
    }
    return rows, meta


def lp_solve(rows, cuts, tlim=600):
    """cuts: list of (coeff dict, degree), each meaning coeff·x <= degree."""
    import scipy.sparse as sp
    from scipy.optimize import linprog
    A, b = osy.to_csr(rows)
    t0 = time.time()
    kwargs = {}
    if cuts:
        ri, ci, dat = [], [], []
        deg = []
        for r, (coeff, degree) in enumerate(cuts):
            for j, v in coeff.items():
                if v:
                    ri.append(r)
                    ci.append(j)
                    dat.append(v)
            deg.append(degree)
        kwargs["A_ub"] = sp.csr_matrix((dat, (ri, ci)), shape=(len(cuts), rows.nvar))
        kwargs["b_ub"] = np.array(deg, dtype=float)
    res = linprog(np.zeros(rows.nvar), A_eq=A, b_eq=b, bounds=(0, 1), method="highs",
                  options={"time_limit": tlim, "presolve": True}, **kwargs)
    return int(res.status), time.time() - t0, res


def residual(rows, x):
    worst = 0.0
    for i in range(len(rows.fam)):
        s = sum(v * float(x[c]) for c, v in zip(rows.cols[i], rows.vals[i]))
        worst = max(worst, abs(s - rows.rhs[i]))
    return worst


def classify(x):
    z, o, f = [], [], []
    for j, v in enumerate(x):
        if v <= TOL:
            z.append(j)
        elif v >= 1 - TOL:
            o.append(j)
        else:
            f.append(j)
    return z, o, f


def _bits(mask):
    out = []
    while mask:
        b = (mask & -mask).bit_length() - 1
        out.append(b)
        mask ^= 1 << b
    return out


def _row_parity(rows):
    """(column bitset, rhs bit, source mask) per row, aggregated."""
    out = []
    for i in range(len(rows.fam)):
        acc, rhs = agg_row(rows, i)
        bits = 0
        for c, v in acc.items():
            if v & 1:
                bits |= 1 << c
        out.append((bits, rhs & 1, 1 << i))
    return out


def _rref(gens):
    """gens: (bits, extra_bit, src).  Returns (pivots dict, inconsistent src or None)."""
    piv = {}
    incon = None
    for bits, extra, src in gens:
        cur, ex, cs = bits, extra, src
        while True:
            hit = None
            for b in piv:
                if (cur >> b) & 1:
                    hit = b
                    break
            if hit is None:
                break
            pb, pe, ps = piv[hit]
            cur ^= pb
            ex ^= pe
            cs ^= ps
        if cur == 0:
            if ex == 1 and incon is None:
                incon = cs
            continue
        b = (cur & -cur).bit_length() - 1
        for ob in list(piv):
            pb, pe, ps = piv[ob]
            if (pb >> b) & 1:
                piv[ob] = (pb ^ cur, pe ^ ex, ps ^ cs)
        piv[b] = (cur, ex, cs)
    return piv, incon


def parity_refutation(rows):
    """Equality-only {0,1/2} certificate: a 0-1 combination with even coefficients and odd rhs."""
    verdict, rank, cert = osy.gf2_eliminate(rows)
    rec = {"verdict": verdict, "rank": rank}
    if cert is None:
        return rec
    acc, rhs = integer_sum(rows, cert)
    odd = sum(1 for v in acc.values() if v & 1)
    rec.update({
        "rows": cert,
        "n_rows": len(cert),
        "families": families(rows, cert),
        "rhs": rhs,
        "odd_coefficients": odd,
        "max_abs_coeff": max((abs(v) for v in acc.values()), default=0),
        "verified": parity_ok(acc, rhs),
    })
    return rec


def _generators(rows, x):
    """Project the row space onto fractional columns, with the tight-bound right-hand side phi."""
    z, o, f = classify(x)
    oset = set(o)
    fpos = {c: i for i, c in enumerate(f)}
    gens = []
    for bits, rhs_bit, src in _row_parity(rows):
        small = 0
        phi = rhs_bit
        rest = bits
        while rest:
            b = (rest & -rest).bit_length() - 1
            rest ^= 1 << b
            if b in fpos:
                small |= 1 << fpos[b]
            elif b in oset:
                phi ^= 1
        gens.append((small, phi, src))
    return gens, f, o


def _materialize(rows, x, src):
    idx = _bits(src)
    acc, rhs = integer_sum(rows, idx)
    bounds = []
    for j, v in list(acc.items()):
        if v & 1 and float(x[j]) >= 1 - TOL:
            acc[j] = v + 1
            rhs += 1
            bounds.append(j)
    acc = {j: v for j, v in acc.items() if v}
    odd_cols = [j for j, v in acc.items() if v & 1]
    weight = sum(float(x[j]) for j in odd_cols)
    coeff, degree = floor_cut(acc, rhs)
    return {
        "rows": idx,
        "n_rows": len(idx),
        "families": families(rows, idx),
        "upper_bounds": bounds,
        "rhs": rhs,
        "odd_coefficients": len(odd_cols),
        "odd_weight": weight,
        "refutation": parity_ok(acc, rhs),
        "cut_nnz": len(coeff),
        "cut_degree": degree,
        "coeff": coeff,
    }


def violated_cuts(rows, x, limit=12):
    """Violated {0,1/2} cuts at x, using equality multipliers and tight upper bounds."""
    gens, fcols, _o = _generators(rows, x)
    piv, incon = _rref(gens)
    found = []
    if incon is not None:
        cut = _materialize(rows, x, incon)
        if cut["odd_weight"] < 1 - 1e-6:
            found.append(cut)
    basis = list(piv.values())
    dim = len(basis)
    rec = {"dim": dim, "fractional": len(fcols), "enumerated": False, "weight0": bool(found)}
    if found and found[0]["refutation"]:
        rec["cuts"] = found
        return rec
    if dim <= ENUM_DIM:
        rec["enumerated"] = True
        xf = [float(x[c]) for c in fcols]
        best = []
        for mask in range(1 << dim):
            bits = 0
            phi = 0
            src = 0
            m = mask
            i = 0
            while m:
                if m & 1:
                    bits ^= basis[i][0]
                    phi ^= basis[i][1]
                    src ^= basis[i][2]
                m >>= 1
                i += 1
            if phi != 1 or src == 0:
                continue
            w = 0.0
            bb = bits
            while bb:
                b = (bb & -bb).bit_length() - 1
                w += xf[b]
                if w >= 1 - 1e-6:
                    break
                bb ^= 1 << b
            else:
                best.append((w, src))
        best.sort()
        seen = set()
        for w, src in best:
            if src in seen:
                continue
            seen.add(src)
            cut = _materialize(rows, x, src)
            if cut["odd_weight"] < 1 - 1e-6:
                found.append(cut)
            if len(found) >= limit:
                break
        rec["candidates"] = len(best)
    else:
        import random
        rec["enumerated"] = False
        rec["note"] = "dimension above 16; weight 0 is complete, other cuts are a 4096-draw sample"
        rng = random.Random(0)
        xf = [float(x[c]) for c in fcols]
        masks = [1 << i for i in range(min(dim, 64))]
        masks += [rng.getrandbits(dim) or 1 for _ in range(4096)]
        best = []
        for mask in masks:
            bits = phi = src = 0
            m = mask
            i = 0
            while m:
                if m & 1:
                    bits ^= basis[i][0]
                    phi ^= basis[i][1]
                    src ^= basis[i][2]
                m >>= 1
                i += 1
            if phi != 1 or src == 0:
                continue
            w = 0.0
            bb = bits
            hit = False
            while bb:
                b = (bb & -bb).bit_length() - 1
                w += xf[b]
                if w >= 1 - 1e-6:
                    hit = True
                    break
                bb ^= 1 << b
            if not hit:
                best.append((w, src))
        best.sort()
        seen_src = set()
        for _w, src in best:
            if src in seen_src:
                continue
            seen_src.add(src)
            cut = _materialize(rows, x, src)
            if cut["odd_weight"] < 1 - 1e-6:
                found.append(cut)
            if len(found) >= limit:
                break
        rec["sample_hits"] = len(best)
    rec["cuts"] = found
    return rec


def mod3_refutation(rows):
    """y in {0,1,2}^m with y A ≡ 0 (mod 3) and y b ≢ 0 (mod 3).  None if the system is consistent mod 3."""
    m = len(rows.fam)
    R = []
    b = []
    y = []
    for i in range(m):
        acc, rhs = agg_row(rows, i)
        R.append({c: v % 3 for c, v in acc.items() if v % 3})
        b.append(rhs % 3)
        y.append({i: 1})

    def sub(j, i, s):
        s %= 3
        if s == 0:
            return
        for c, v in R[i].items():
            t = (R[j].get(c, 0) - s * v) % 3
            if t:
                R[j][c] = t
            else:
                R[j].pop(c, None)
        b[j] = (b[j] - s * b[i]) % 3
        for r, v in y[i].items():
            t = (y[j].get(r, 0) - s * v) % 3
            if t:
                y[j][r] = t
            else:
                y[j].pop(r, None)

    def scale(i, s):
        R[i] = {c: (v * s) % 3 for c, v in R[i].items()}
        b[i] = (b[i] * s) % 3
        y[i] = {r: (v * s) % 3 for r, v in y[i].items()}

    piv = {}
    for i in range(m):
        while True:
            hits = [c for c in R[i] if c in piv]
            if not hits:
                break
            for c in hits:
                sub(i, piv[c], R[i][c])
        if not R[i]:
            if b[i] % 3 != 0:
                return _mod3_check(rows, y[i], b[i])
            continue
        c = min(R[i])
        scale(i, pow(int(R[i][c]), -1, 3))
        piv[c] = i
        for j in range(m):
            if j != i and R[j].get(c, 0):
                sub(j, i, R[j][c])
    return {"verdict": "consistent", "rank": len(piv)}


def _mod3_check(rows, y, rhs_mod):
    acc = {}
    rhs = 0
    nz = []
    for i, coef in y.items():
        if coef % 3 == 0:
            continue
        nz.append(i)
        rhs += coef * int(rows.rhs[i])
        row, _ = agg_row(rows, i)
        for c, v in row.items():
            acc[c] = acc.get(c, 0) + coef * v
    bad = [c for c, v in acc.items() if v % 3]
    return {
        "verdict": "inconsistent" if not bad and rhs % 3 else "check_failed",
        "verified": not bad and rhs % 3 != 0,
        "rhs": rhs,
        "rhs_mod3": rhs % 3,
        "n_rows": len(nz),
        "families": families(rows, nz),
        "nonzero_coeff_mod3": len(bad),
        "rows": nz,
        "multipliers": {str(i): int(y[i]) for i in nz},
    }


def mod4_status(rows):
    raw = [pack(rows.cols[i], rows.vals[i]) for i in range(len(rows.fam))]
    t0 = time.time()
    rec = solve_mod4(raw, rows.rhs)
    rec.pop("x", None)
    rec["s"] = round(time.time() - t0, 2)
    return rec


def negative_row(rows):
    """A single row with nonnegative coefficients and a negative right-hand side."""
    for i in range(len(rows.fam)):
        acc, rhs = agg_row(rows, i)
        if rhs < 0 and all(v > 0 for v in acc.values()):
            return {
                "row": i,
                "family": rows.fam[i],
                "note": rows.note[i],
                "rhs": rhs,
                "nnz": len(acc),
                "min_coeff": min(acc.values()) if acc else None,
                "verified": True,
            }
    return None


def cut_public(cut):
    out = {k: v for k, v in cut.items() if k != "coeff"}
    out["rows"] = list(out["rows"])
    return out


def modk_pair_cuts(rows, x, k, limit=8, budget=30.0):
    """Cheap mod-k cuts: multiplier 1/k on one row or on a sum of two rows.

    Valid because the rows are equalities and x >= 0.  A cut is kept only when
    it is violated by x by at least 1e-6.  Subsets of size greater than 2 are not searched.
    """
    aggs = [agg_row(rows, i) for i in range(len(rows.fam))]

    def score(acc, rhs):
        gap = (rhs % k) / k
        if gap == 0:
            return None
        s = 0.0
        for j, a in acc.items():
            r = a % k
            if r:
                s += (r / k) * float(x[j])
                if s >= gap - 1e-6:
                    return None
        return gap - s

    t0 = time.time()
    hits = []
    incomplete = False
    for i, (acc, rhs) in enumerate(aggs):
        sc = score(acc, rhs)
        if sc:
            hits.append((sc, (i,), acc, rhs))
    m = len(aggs)
    for i in range(m):
        if time.time() - t0 > budget:
            incomplete = True
            break
        ai, bi = aggs[i]
        for j in range(i + 1, m):
            aj, bj = aggs[j]
            acc = dict(ai)
            for c, v in aj.items():
                acc[c] = acc.get(c, 0) + v
            acc = {c: v for c, v in acc.items() if v}
            sc = score(acc, bi + bj)
            if sc:
                hits.append((sc, (i, j), acc, bi + bj))
    hits.sort(key=lambda t: -t[0])
    out = []
    for sc, idx, acc, rhs in hits[:limit]:
        coeff, degree = cg_floor(acc, rhs, k)
        out.append({"rows": list(idx), "k": k, "violation": sc, "coeff": coeff,
                    "cut_degree": degree, "rhs": rhs})
    return {"cuts": out, "incomplete": incomplete, "examined_s": round(time.time() - t0, 2)}


def run_rounds(rows, max_rounds=6, cuts_per_round=8, do_mod=True, resolve_tlim=120):
    t0 = time.time()
    rec = {"fp": fingerprint(rows)}
    pref = parity_refutation(rows)
    # keep the index list out of the bulky echo; the caller stores it
    rec["parity"] = {k: v for k, v in pref.items() if k != "rows"}
    if pref.get("verified"):
        rec["parity"]["rows"] = pref["rows"]
    st, dt, res = lp_solve(rows, [])
    rec["lp"] = {"status": st, "s": round(dt, 2)}
    if st == 0 and res.x is not None:
        rec["lp"]["residual"] = residual(rows, res.x)
        z, o, f = classify(res.x)
        rec["lp"]["at_0"] = len(z)
        rec["lp"]["at_1"] = len(o)
        rec["lp"]["fractional"] = len(f)
    if st == 2:
        neg = negative_row(rows)
        rec["negative_row"] = neg
        rec["verdict"] = "infeasible (one row)" if neg else "infeasible (LP, no one-row certificate)"
    elif pref.get("verified"):
        coeff, degree = floor_cut(*integer_sum(rows, pref["rows"]))
        st2, dt2, _ = lp_solve(rows, [(coeff, degree)])
        rec["cut_lp"] = {"status": st2, "s": round(dt2, 2), "degree": degree, "nnz": len(coeff)}
        rec["verdict"] = "refuted ({0,1/2})" if st2 == 2 else "parity certificate, LP re-solve not infeasible"
        rec["certificate_rows"] = len(pref["rows"])
    elif st == 0 and res.x is not None:
        rounds = []
        cuts = []
        x = res.x
        verdict = "LP feasible, no violated {0,1/2} cut found"
        for r in range(max_rounds):
            found = violated_cuts(rows, x)
            take = []
            for c in found["cuts"][:cuts_per_round]:
                if c["refutation"]:
                    take = [c]
                    break
                take.append(c)
            rounds.append({
                "round": r,
                "dim": found["dim"],
                "enumerated": found["enumerated"],
                "weight0": found["weight0"],
                "n_cuts": len(take),
                "best_weight": None if not take else round(take[0]["odd_weight"], 6),
                "note": found.get("note"),
            })
            if not take:
                break
            for c in take:
                cuts.append((c["coeff"], c["cut_degree"]))
            if any(c["refutation"] for c in take):
                st2, dt2, res2 = lp_solve(rows, cuts)
                rounds[-1]["lp_status"] = st2
                rounds[-1]["lp_s"] = round(dt2, 2)
                verdict = "refuted ({0,1/2})" if st2 == 2 else "refutation cut, LP re-solve not infeasible"
                break
            st2, dt2, res2 = lp_solve(rows, cuts, tlim=resolve_tlim)
            rounds[-1]["lp_status"] = st2
            rounds[-1]["lp_s"] = round(dt2, 2)
            if st2 == 2:
                verdict = "LP infeasible after cuts"
                break
            if st2 != 0 or res2.x is None:
                verdict = "LP time limit after cuts" if st2 == 1 else "LP undecided after cuts"
                break
            x = res2.x
            rounds[-1]["residual"] = residual(rows, x)
            rounds[-1]["fractional"] = len(classify(x)[2])
        else:
            verdict = "round cap, LP still feasible"
        rec["rounds"] = rounds
        rec["n_cuts"] = len(cuts)
        rec["verdict"] = verdict
        if res.x is not None and not str(verdict).startswith("refuted") and not str(verdict).startswith("LP infeasible"):
            mk = []
            for k in (3, 4):
                got = modk_pair_cuts(rows, res.x, k)
                mk.append({"k": k, "n": len(got["cuts"]), "incomplete": got["incomplete"],
                           "s": got["examined_s"],
                           "best": None if not got["cuts"] else round(got["cuts"][0]["violation"], 6),
                           "best_rows": None if not got["cuts"] else got["cuts"][0]["rows"]})
            rec["modk_pairs"] = mk
    else:
        rec["verdict"] = "LP undecided"
    if do_mod and rec.get("verdict", "").startswith("refuted") is not None:
        if not pref.get("verified"):
            rec["mod3"] = {k: v for k, v in mod3_refutation(rows).items() if k != "rows"}
            rec["mod4"] = mod4_status(rows)
        else:
            rec["mod3"] = {"skipped": "parity refutation already verified"}
            rec["mod4"] = {"skipped": "parity refutation already verified"}
    rec["wall_s"] = round(time.time() - t0, 2)
    return rec


def selftest():
    rows = osy.Rows()
    rows.add_vars(1)
    r = rows.add("t", 1)
    rows.acc(r, 0, 2)
    pref = parity_refutation(rows)
    ok = pref.get("verified") and pref["rhs"] == 1 and pref["odd_coefficients"] == 0
    print("selftest 2x=1", "ok" if ok else pref)

    rows2 = osy.Rows()
    rows2.add_vars(2)
    for rhs, cols in ((1, (0, 1)), (1, (0, 1)), (1, (0, 1))):
        r = rows2.add("t", rhs)
        for c in cols:
            rows2.acc(r, c, 1)
    # three copies of x+y = 1.  Sum of all three: 3x+3y = 3, not an even/odd refutation.
    # Two of them: 2x+2y = 2, rhs even.  The interesting system is below.

    rows3 = osy.Rows()
    rows3.add_vars(3)
    for cols in ((0, 1), (0, 2), (1, 2)):
        r = rows3.add("t", 1)
        for c in cols:
            rows3.acc(r, c, 1)
    pref3 = parity_refutation(rows3)
    ok3 = pref3.get("verified") and pref3["rhs"] == 3 and pref3["n_rows"] == 3
    print("selftest triangle", "ok" if ok3 else pref3)

    # feasible: x = 1
    rows4 = osy.Rows()
    rows4.add_vars(1)
    r = rows4.add("t", 1)
    rows4.acc(r, 0, 1)
    pref4 = parity_refutation(rows4)
    ok4 = pref4["verdict"] == "consistent" and "verified" not in pref4
    print("selftest x=1", "ok" if ok4 else pref4)

    # mod 3: 3x = 1 is NOT a mod-3 obstruction (3≡0, rhs≡1) yes it is: coeff 3≡0, rhs 1.
    rows5 = osy.Rows()
    rows5.add_vars(1)
    r = rows5.add("t", 1)
    rows5.acc(r, 0, 3)
    m3 = mod3_refutation(rows5)
    ok5 = m3.get("verified") and m3["rhs_mod3"] == 1
    print("selftest 3x=1", "ok" if ok5 else m3)

    rows6 = osy.Rows()
    rows6.add_vars(1)
    r = rows6.add("t", 0)
    rows6.acc(r, 0, 3)
    m6 = mod3_refutation(rows6)
    ok6 = m6["verdict"] == "consistent"
    print("selftest 3x=0", "ok" if ok6 else m6)
    path = os.path.join(OUT, "selftest.opb")
    os.makedirs(OUT, exist_ok=True)
    write_opb(rows, path)
    match, info = opb_matches(rows, path)
    print("selftest opb", "ok" if match else info)
    good = ok and ok3 and ok4 and ok5 and ok6 and match
    print("selftest", "PASS" if good else "FAIL")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(selftest())
