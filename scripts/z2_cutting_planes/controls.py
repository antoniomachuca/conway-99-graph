"""Controls for prompt 36, before any search on the 299 classes.  EXPLORED.

  python3 -I controls.py

1. k3, all 11 classes.  The pipeline must refute each.  The known certificate is one
   {0,1/2} cut: 51 rows, even coefficients, right-hand side 63.
2. Encoding.  The OPB of class 0 is parsed back and compared with optsys.py row by row.
   GF(2) rank and the LP status are compared with note 37 section 7.4 (lp1/c000.json).
3. Gamma3, inv 0, anchor 2, own option plus 50 random options per orbit (seed 1, the
   same draw as intstep_controls.py).  The known point has to satisfy every row and
   every cut this separator emits.  The LP must be feasible.
"""
import json
import os
import random
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib  # noqa: E402
import optsys as osy  # noqa: E402
from intstep import block_type  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable
OUT = os.path.join(lib.OUT, "controls")
LP1 = os.path.expanduser("~/conway_scratch/even_block_20261030/intstep/lp1/c000.json")
K3_0 = os.path.expanduser("~/conway_scratch/even_block_20261030/intstep/k3/k3_00.json")
CTL = os.path.expanduser("~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl")


def dump(name, rec):
    os.makedirs(OUT, exist_ok=True)
    path = os.path.join(OUT, name)
    with open(path, "w") as fh:
        json.dump(rec, fh)
    return path


def slim(rec):
    out = json.loads(json.dumps(rec, default=str))
    par = out.get("parity") or {}
    if "rows" in par:
        par["rows"] = f"<{len(par['rows'])} indices>"
    return out


def check_k3(idx):
    rows, meta = lib.build_star(idx, "k3")
    t0 = time.time()
    rec = lib.run_rounds(rows, do_mod=False)
    rec["meta"] = meta
    rec["build_and_rounds_s"] = round(time.time() - t0, 2)
    par = rec.get("parity") or {}
    cert = par.get("rows")
    verified_proc = None
    if cert and par.get("verified"):
        cpath = dump(f"k3_{idx:02d}_cert.json", cert)
        proc = subprocess.run(
            [PY, "-I", os.path.join(HERE, "verify_cert.py"), "k3", str(idx), cpath],
            capture_output=True, text=True)
        verified_proc = {"rc": proc.returncode, "out": proc.stdout.strip()}
    known = json.load(open(K3_0))["gf2"]["cert"]
    same = (par.get("n_rows") == known["rows"] and par.get("rhs") == known["rhs"]
            and par.get("odd_coefficients") == known["odd_coefficients"]
            and par.get("families") == known["families"])
    ok = (par.get("verified") is True and same and rec["lp"]["status"] == 0
          and rec.get("cut_lp", {}).get("status") == 2
          and verified_proc and verified_proc["rc"] == 0)
    rec["known_certificate_shape"] = same
    rec["independent_check"] = verified_proc
    rec["control_ok"] = ok
    dump(f"k3_{idx:02d}.json", {k: v for k, v in rec.items() if k != "parity" or True})
    # the cert file is the index list; the summary json may contain it too
    print(json.dumps({
        "k3": idx, "ok": ok, "verdict": rec["verdict"], "lp": rec["lp"],
        "cut_lp": rec.get("cut_lp"), "n_rows": par.get("n_rows"), "rhs": par.get("rhs"),
        "families": par.get("families"), "odd": par.get("odd_coefficients"),
        "independent_rc": None if not verified_proc else verified_proc["rc"],
        "wall_s": rec["wall_s"],
    }), flush=True)
    return ok


def check_encode():
    rows, meta = lib.build_star(0, "class")
    rec = lib.run_rounds(rows, do_mod=True)
    opb = os.path.join(OUT, "class0.opb")
    lib.write_opb(rows, opb)
    match, info = lib.opb_matches(rows, opb)
    old = json.load(open(LP1))
    cmp = {
        "vars": meta["vars"] == old["vars"] == 48000,
        "rows": meta["rows"] == old["rows"] == 379,
        "gf2_rank": rec["parity"]["rank"] == old["gf2"]["rank"] == 245,
        "gf2_verdict": rec["parity"]["verdict"] == old["gf2"]["verdict"] == "consistent",
        "lp_status": rec["lp"]["status"] == old["lp"]["status"] == 0,
        "opb_bytes": os.path.getsize(opb),
        "opb_match": match,
        "opb_info": info,
        "f_e": meta["f_e"],
        "type0": meta["type0"],
        "twisted": meta["twisted"],
    }
    cmp["ok"] = all(cmp[k] for k in ("vars", "rows", "gf2_rank", "gf2_verdict", "lp_status", "opb_match"))
    summary = slim(rec)
    summary["encode"] = cmp
    summary["meta"] = meta
    dump("class0.json", summary)
    print(json.dumps({"encode": cmp, "verdict": rec["verdict"], "rounds": rec.get("rounds"),
                      "mod3": rec.get("mod3"), "mod4_verdict": (rec.get("mod4") or {}).get("verdict"),
                      "wall_s": rec["wall_s"]}), flush=True)
    return cmp["ok"], rec


def build_gamma(extra=50):
    import pickle
    C = [c for c in pickle.load(open(CTL, "rb")) if c["graph"] == "Gamma3"]
    c = C[0]
    m = c["m"]
    k = 2 * m
    e = 2
    u = 2 * e
    stars = {p: (c["mu"][p], c["nu"][p]) for p in range(2 * m)}
    K = {tuple(sorted(p)) for p in c["K"]}
    sat = tuple(sorted(j for j in range(m) if j != e and tuple(sorted((e, j))) in K))
    idx, phi = c["idx"], c["phi"]
    true = {}
    for oi, (x, y) in enumerate(osy.far_orbits(m, {e})):
        v = (x, y)
        tv = tuple(sorted((x ^ 1, y ^ 1)))
        A = sum(1 << z for z in phi[u][idx[v]])
        B = sum(1 << z for z in phi[u][idx[tv]])
        true[oi] = (A, B)
    t0 = time.time()
    an_full = osy.Anchor(m, e, stars[u][0], stars[u][1], sat, False, stars=stars)
    print(f"gamma full anchor {len(an_full.opts)} options in {time.time() - t0:.1f}s", flush=True)
    per = {}
    for o in an_full.opts:
        per.setdefault(o[0], []).append((o[3], o[4]))
    missing = sum(1 for oi, ab in true.items() if ab not in per.get(oi, []))
    rng = random.Random(1)
    chosen = {}
    for oi, lst in per.items():
        others = [ab for ab in lst if ab != true[oi]]
        chosen[oi] = set([true[oi]] + rng.sample(others, min(extra, len(others))))
    keep = lambda oi, A, B, chosen=chosen: (A, B) in chosen[oi]
    an = osy.Anchor(m, e, stars[u][0], stars[u][1], sat, False, stars=stars, keep=keep)
    rows, _bases, _nl = osy.build(m, k, [an], links=False)
    pos = {(o[0], o[3], o[4]): j for j, o in enumerate(an.opts)}
    import numpy as np
    x = np.zeros(rows.nvar, dtype=np.int64)
    absent = 0
    for oi, (A, B) in true.items():
        j = pos.get((oi, A, B))
        if j is None:
            absent += 1
        else:
            x[j] = 1
    bad = osy.check_point(rows, x)
    meta = {
        "graph": "Gamma3", "inv": 0, "anchor": e, "m": m, "k": k,
        "sat": list(sat),
        "block": block_type(stars[u][0], stars[u][1],
                            [j for j in range(m) if j != e and j not in sat]),
        "full_options": len(an_full.opts),
        "options": len(an.opts),
        "rows": len(rows.fam),
        "true_missing_from_full": missing,
        "true_missing_from_reduced": absent,
        "rows_violated_by_point": len(bad),
    }
    return rows, x, meta


def check_gamma():
    rows, x, meta = build_gamma(50)
    bad_random = 0
    rng = random.Random(2)
    m = len(rows.fam)
    for _ in range(30):
        idx = rng.sample(range(m), 25)
        acc, rhs = lib.integer_sum(rows, idx)
        coeff, degree = lib.floor_cut(acc, rhs)
        if lib.dot_cut(coeff, degree, x) > 0:
            bad_random += 1
    rec = lib.run_rounds(rows, do_mod=False)
    cut_bad = []
    # run_rounds does not return the cut dicts.  Regenerate from the LP solution if feasible.
    emitted = None
    if rec["lp"]["status"] == 0:
        _st, _dt, res = lib.lp_solve(rows, [])
        found = lib.violated_cuts(rows, res.x)
        emitted = []
        for c in found["cuts"]:
            gap = lib.dot_cut(c["coeff"], c["cut_degree"], x)
            emitted.append({"n_rows": c["n_rows"], "refutation": c["refutation"],
                            "odd_weight": c["odd_weight"], "point_slack": int(gap)})
            if gap > 0 or c["refutation"]:
                cut_bad.append(c["n_rows"])
        rec_cuts = {k: v for k, v in found.items() if k != "cuts"}
    else:
        rec_cuts = None
    ok = (meta["rows_violated_by_point"] == 0 and meta["true_missing_from_reduced"] == 0
          and bad_random == 0 and rec["lp"]["status"] == 0 and not cut_bad
          and rec["verdict"] != "refuted ({0,1/2})")
    out = {"meta": meta, "random_cg_violations": bad_random, "lp": rec["lp"],
           "verdict": rec["verdict"], "rounds": rec.get("rounds"),
           "emitted": emitted, "search": rec_cuts, "control_ok": ok}
    dump("gamma.json", out)
    print(json.dumps({k: out[k] for k in ("meta", "random_cg_violations", "lp", "verdict",
                                          "emitted", "control_ok")}), flush=True)
    return ok


def main():
    os.makedirs(OUT, exist_ok=True)
    rc = lib.selftest()
    if rc != 0:
        print("SELFTEST FAIL", flush=True)
        return rc
    k3_ok = True
    for i in range(11):
        k3_ok = check_k3(i) and k3_ok
    if k3_ok:
        rows, _meta = lib.build_star(0, "k3")
        extra = {"mod3": lib.mod3_refutation(rows), "mod4": lib.mod4_status(rows)}
        extra["mod3"].pop("rows", None)
        extra["mod3"].pop("multipliers", None)
        dump("k3_mod.json", extra)
        print(json.dumps({"k3_mod3": extra["mod3"].get("verdict"),
                          "k3_mod4": extra["mod4"].get("verdict"),
                          "k3_mod4_reason": extra["mod4"].get("reason")}), flush=True)
    enc_ok, _enc = check_encode()
    gam_ok = check_gamma()
    summary = {"selftest": True, "k3": k3_ok, "encode": enc_ok, "gamma": gam_ok}
    dump("summary.json", summary)
    print(json.dumps(summary), flush=True)
    return 0 if k3_ok and enc_ok and gam_ok else 1


if __name__ == "__main__":
    sys.exit(main())
