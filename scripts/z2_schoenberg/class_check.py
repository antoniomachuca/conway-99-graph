"""Task 3 of prompt 33: the 318 (5,1) classes at one edge.  EXPLORED tool.

  python3 -I scripts/z2_schoenberg/class_check.py screen
  python3 -I scripts/z2_schoenberg/class_check.py certify

No solvers.  `screen` builds G_S for every class from its star maps
(intstep.global_star, kedges [1], free edges [2..6], anchor edge 0), tests
G_t^{(n')}(G_S) and G_t^{(safe)}(G_S) for t = 1..10 in both eigenspaces of
srg(99,14,1,2) in float, and writes classes_screen.json under
~/conway_scratch/schoenberg_20261031/.  t = 1 is reported separately.
`certify` re-checks every float failure in exact rational arithmetic and
searches a rational certificate vector (task 4).
"""
import json
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))           # scripts/
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "z2_even_block"))
import numpy as np  # noqa: E402
import schoenberg as sch  # noqa: E402
from intstep import global_star  # noqa: E402
from star_twist import stats as star_stats  # noqa: E402

OUTDIR = os.path.expanduser("~/conway_scratch/schoenberg_20261031")
CLASSES = os.path.join(OUTDIR, "..", "even_block_20261030",
                       "intstep", "classes_n5c.json")
CLASSES = os.path.normpath(CLASSES)
TOL = -1e-9


def load_classes():
    with open(CLASSES) as fh:
        return json.load(fh)["classes"]


def class_maps(cls):
    mu, nu = global_star(cls["mu"], cls["nu"], [1], [2, 3, 4, 5, 6])
    return mu, nu


def specs14():
    out = []
    for spec in sch.srg_eigenspaces(99, 14):
        out.append((spec, spec["mult"] - 14, spec["mult"]))  # (spec, n', safe)
    return out


def screen():
    t0 = time.time()
    classes = load_classes()
    twin = {x: x ^ 1 for x in range(14)}
    D = list(range(2, 14))
    records = []
    for idx, cls in enumerate(classes):
        mu, nu = class_maps(cls)
        st = star_stats(cls)
        rec = {"class": idx, "orbit": cls["orbit"], "f_e": st["f"],
               "type": st["type"], "twisted": st["twisted"], "eig": {}}
        for spec, nprime, safe in specs14():
            _S, G = sch.formula_gram_maps(14, twin, (0, 1), D, mu, nu, spec,
                                          exact=False)
            entry = {}
            for label, nn in (("nprime", nprime), ("safe", safe)):
                mins = sch.gegenbauer_min_eigs(G, nn, 10)
                entry[label] = {"n": nn, "min_eig_by_t": mins}
            rec["eig"][str(spec["theta"])] = entry
        records.append(rec)
        if (idx + 1) % 100 == 0:
            print(f"  {idx + 1}/{len(classes)} classes, {time.time() - t0:.0f}s",
                  flush=True)
    os.makedirs(OUTDIR, exist_ok=True)
    with open(os.path.join(OUTDIR, "classes_screen.json"), "w") as fh:
        json.dump({"classes": records}, fh)
    summary = summarise(records)
    summary["wall_s"] = round(time.time() - t0, 1)
    with open(os.path.join(OUTDIR, "classes_summary.json"), "w") as fh:
        json.dump(summary, fh, indent=1)
    print(json.dumps(summary, indent=1), flush=True)


def failures_of(records, twisted=None):
    """(class, theta, dim_label, t, min_eig) with min_eig < TOL, t >= 2 or t == 1."""
    out = []
    for rec in records:
        if twisted is not None and rec["twisted"] != twisted:
            continue
        for theta, entry in rec["eig"].items():
            for label, data in entry.items():
                for t, mv in enumerate(data["min_eig_by_t"], start=1):
                    if mv < TOL:
                        out.append((rec["class"], theta, label, t, mv))
    return out


def summarise(records):
    def block(recs):
        fails = failures_of(recs)
        by = {}
        for (c, th, label, t, mv) in fails:
            by.setdefault((th, label, t), []).append(c)
        return {
            "n_classes": len(recs),
            "failures_t_ge_1": len(fails),
            "failures_by_theta_dim_t": {f"{k[0]}|{k[1]}|t={k[2]}": v
                                        for k, v in sorted(by.items())},
            "classes_with_failure": sorted({c for (c, *_r) in fails}),
            "t1_min": min(rec["eig"][th][label]["min_eig_by_t"][0]
                          for rec in recs for th in rec["eig"]
                          for label in rec["eig"][th]),
        }
    untw = [r for r in records if not r["twisted"]]
    tw = [r for r in records if r["twisted"]]
    return {"all": block(records), "untwisted": block(untw),
            "twisted": block(tw),
            "untwisted_failing_classes": block(untw)["classes_with_failure"]}


def find_certificate(idx, theta_want, nprime, t):
    """Exact rational certificate for one (class, eigenspace, n, t), or None.

    Float eigenvector -> scaled integer rounding at growing scales; each
    candidate is checked with exact Fraction arithmetic.
    """
    classes = load_classes()
    twin = {x: x ^ 1 for x in range(14)}
    D = list(range(2, 14))
    mu, nu = class_maps(classes[idx])
    spec = next(s for s in sch.srg_eigenspaces(99, 14)
                if str(s["theta"]) == theta_want)
    _S, Ge = sch.formula_gram_maps(14, twin, (0, 1), D, mu, nu, spec,
                                   exact=True)
    M = sch.gegenbauer_matrix_exact(Ge, nprime, t)
    _S, Gf = sch.formula_gram_maps(14, twin, (0, 1), D, mu, nu, spec,
                                   exact=False)
    Mf = sch.gegenbauer_matrix_float(Gf, nprime, t)
    vals, vecs = np.linalg.eigh(Mf)
    v0 = vecs[:, 0]
    for scale in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7):
        v = [int(round(float(x) * scale)) for x in v0]
        if all(x == 0 for x in v):
            continue
        q = sch.quad_form_exact(M, v)
        if q < 0:
            return {"class": idx, "theta": theta_want, "n": nprime, "t": t,
                    "float_min_eig": float(vals[0]),
                    "v": v, "vTv_exact": str(q),
                    "cert_size": max(abs(x) for x in v),
                    "scale": scale}
    return {"class": idx, "theta": theta_want, "n": nprime, "t": t,
            "float_min_eig": float(vals[0]), "v": None,
            "note": "no rounded certificate found"}


def certify():
    with open(os.path.join(OUTDIR, "classes_screen.json")) as fh:
        records = json.load(fh)["classes"]
    fails = failures_of(records)
    print(f"{len(fails)} float failures (class, theta, dim, t)", flush=True)
    certs = []
    for (idx, theta, label, t, _mv) in fails:
        spec = next(s for s in sch.srg_eigenspaces(99, 14)
                    if str(s["theta"]) == theta)
        nprime = spec["mult"] - 14 if label == "nprime" else spec["mult"]
        cert = find_certificate(idx, theta, nprime, t)
        cert["dim"] = label
        cert["twisted"] = records[idx]["twisted"]
        cert["f_e"] = records[idx]["f_e"]
        certs.append(cert)
        print(json.dumps({k: cert[k] for k in
                          ("class", "theta", "dim", "t", "float_min_eig",
                           "vTv_exact", "cert_size", "twisted")
                          if k in cert}), flush=True)
    with open(os.path.join(OUTDIR, "classes_certs.json"), "w") as fh:
        json.dump({"certificates": certs}, fh, indent=1)
    print(f"certified {sum(1 for c in certs if c.get('v') is not None)}"
          f" of {len(certs)}", flush=True)


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else "screen"
    if cmd == "screen":
        screen()
    elif cmd == "certify":
        certify()
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
