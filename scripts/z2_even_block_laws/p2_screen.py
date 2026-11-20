"""Prompt 46, P2 screen: even-block maps on the q0 control involutions (EXPLORED tool, 2026-11-06).

  python3 -I -B p2_screen.py [GRAPH|all [OUTDIR]]

GRAPH (optional) restricts the run to one graph (BvLS, Gamma4, Gamma3, Paley9, Gamma');
then the outputs are OUTDIR/p2_<graph>.out and .json.  Without GRAPH (or with "all") all
363 control involutions are screened into OUTDIR/p2_screen.out and .json.

Input: the pickle of p46_screens.PKL.  The graph is rebuilt with p46_screens.build.
Interpretation notes:
  - z2 in w: for each z in Tpts, w = iy^{-1}(z) and z2 = ip(w) = sigma(z); the boolean is
    "z2 in NE[w]" with w = ip^{-1}(z2) = iy^{-1}(z).
  - Names starting with "check:" must be True; names starting with "agree:" must be True
    (A == B or python == numpy).  Any False there is a failure of the screen.
  - An instance whose check fails is counted as skipped and nothing downstream is recorded.
  - An instance with Tpts empty (Paley9, m = 2) is counted as empty.
"""
import json
import os
import pickle
import sys
from collections import Counter, defaultdict

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from p46_screens import PKL, build  # noqa: E402

DEFAULT_OUT = "/Users/antoniomachuca/conway_scratch/even_block_p46/p2"

BOOLS = defaultdict(lambda: defaultdict(Counter))
PER_U = defaultdict(lambda: defaultdict(Counter))
INST = Counter()
EMPTY = Counter()
SKIPPED = Counter()


def rec(name, val, g):
    v = bool(val)
    BOOLS[name][g][str(v)] += 1
    return v


def rec_u(name, val, g):
    PER_U[name][g][str(val)] += 1


def screen_instance(g, m, k, NE, nf, F, fv, mu, nu, phi, e, lg, p, y):
    INST[g] += 1
    pp, yy = p ^ 1, y ^ 1
    lines_eg = {2 * e, 2 * e + 1, 2 * lg, 2 * lg + 1}
    Tpts = [z for z in range(k) if z not in lines_eg]
    Tset = set(Tpts)
    VTT = {j for j in range(nf) if NE[j][0] in Tset and NE[j][1] in Tset}
    M = {j for j in range(nf) if NE[j][0] in lines_eg or NE[j][1] in lines_eg}
    u = fv(p, y)
    N = {int(j) for j in np.nonzero(F[u])[0]}
    want = {fv(p, yy), fv(pp, y)}

    ok = True
    ok &= rec("check: N meets line e or g == {p,y'} and {p',y}", (N & M) == want, g)
    ok &= rec("check: |N cap VTT| == k-4", len(N & VTT) == k - 4, g)
    ok &= rec("check: every far neighbour of u is in {p,y'},{p',y} or VTT", N <= (want | VTT), g)
    if not ok:
        SKIPPED[g] += 1
        return
    if not Tpts:
        EMPTY[g] += 1
        return

    NT = sorted(N & VTT)

    # matching: two methods
    match = {}
    ok_py = True
    for w in NT:
        nb = [v for v in NT if F[w, v]]
        if len(nb) == 1:
            match[w] = nb[0]
        else:
            ok_py = False
    ok_py = rec("check: each NT vertex has exactly one NT neighbour (python loop)", ok_py, g)
    rs = F[np.ix_(NT, NT)].sum(axis=1)
    ok_np = rec("check: numpy row sums on NT are all 1", bool((rs == 1).all()), g)
    rec("agree: matching python == numpy", ok_py == ok_np, g)
    if not (ok_py and ok_np):
        SKIPPED[g] += 1
        return
    rec("check: match is an involution", all(match[match[w]] == w for w in NT), g)

    # index maps: method A from F, method B from phi
    def phiA(q, w):
        return {z for z in range(k) if z // 2 != q // 2 and F[w, fv(q, z)]}

    iy, ip = {}, {}
    AB_Y = AB_P = okY = okP = True
    for w in NT:
        Ay = phiA(y, w)
        Ap = phiA(p, w)
        AB_Y &= Ay == set(phi[y][w])
        AB_P &= Ap == set(phi[p][w])
        okY &= p in Ay and len(Ay) == 2 and all(x in Tset for x in Ay - {p})
        okP &= y in Ap and len(Ap) == 2 and all(x in Tset for x in Ap - {y})
        if p in Ay and len(Ay) == 2:
            iy[w] = (Ay - {p}).pop()
        if y in Ap and len(Ap) == 2:
            ip[w] = (Ap - {y}).pop()
    rec("agree: Phi_y(w) A==B for all w in NT", AB_Y, g)
    rec("agree: Phi_p(w) A==B for all w in NT", AB_P, g)
    okY = rec("check: Phi_y(w) == {p,z}, z in Tpts, for all w in NT", okY, g)
    okP = rec("check: Phi_p(w) == {y,z2}, z2 in Tpts, for all w in NT", okP, g)
    if not (okY and okP):
        SKIPPED[g] += 1
        return
    iy_inv = {v: w for w, v in iy.items()}
    ip_inv = {v: w for w, v in ip.items()}
    okB = rec("check: iy and ip are bijections NT -> Tpts",
              len(set(iy.values())) == len(NT) == len(Tset) == len(set(ip.values()))
              and set(iy.values()) == Tset and set(ip.values()) == Tset, g)
    if not okB:
        SKIPPED[g] += 1
        return

    pi = {z: iy[match[iy_inv[z]]] for z in Tpts}
    rho = {z: ip[match[ip_inv[z]]] for z in Tpts}
    sig = {z: ip[iy_inv[z]] for z in Tpts}
    rec("check: pi is a permutation of Tpts", sorted(pi.values()) == sorted(Tpts), g)
    rec("check: rho is a permutation of Tpts", sorted(rho.values()) == sorted(Tpts), g)

    mup, nup, muy, nuy = mu[p], nu[p], mu[y], nu[y]
    for z in Tpts:
        z1 = z ^ 1
        for nm, f in (("pi", pi), ("rho", rho)):
            rec(f"{nm}: {nm}(z)==z^1", f[z] == z1, g)
            rec(f"{nm}: {nm}(z)==mu_p(z)", f[z] == mup[z], g)
            rec(f"{nm}: {nm}(z)==nu_p(z)", f[z] == nup[z], g)
            rec(f"{nm}: {nm}(z)==mu_y(z)", f[z] == muy[z], g)
            rec(f"{nm}: {nm}(z)==nu_y(z)", f[z] == nuy[z], g)
            rec(f"{nm}: {nm}(z^1)=={nm}(z)^1", f[z1] == (f[z] ^ 1), g)
        rec("sigma: sigma(z)==z", sig[z] == z, g)
        rec("sigma: sigma(z)==z^1", sig[z] == z1, g)
        rec("sigma: sigma(z)==mu_p(z)", sig[z] == mup[z], g)
        rec("sigma: sigma(z)==nu_p(z)", sig[z] == nup[z], g)
        rec("sigma: sigma(z)==mu_y(z)", sig[z] == muy[z], g)
        rec("sigma: sigma(z)==nu_y(z)", sig[z] == nuy[z], g)
        w = iy_inv[z]
        rec("sigma: z in w (w=iy^-1(z))", z in NE[w], g)
        z2 = sig[z]
        w2 = ip_inv[z2]
        rec("sigma: z2 in w (z2=sigma(z), w=ip^-1(z2))", z2 in NE[w2], g)
        rec("pi: pi(z) on the same line as z", pi[z] // 2 == z // 2, g)
        rec("rho: rho(z)==pi(z)", rho[z] == pi[z], g)

    # per-u counts
    lines_off = [h for h in range(m) if h not in (e, lg)]
    for nm, f in (("pi", pi), ("rho", rho)):
        rec_u(f"{nm}: lines h off e,g whose 2 points map onto a line",
              sum(1 for h in lines_off if f[2 * h] // 2 == f[2 * h + 1] // 2), g)
        rec_u(f"{nm}: lines h off e,g mapped onto themselves",
              sum(1 for h in lines_off if {f[2 * h], f[2 * h + 1]} == {2 * h, 2 * h + 1}), g)
    rec_u("pi commutes with z->z^1 on Tpts", all(pi[z ^ 1] == (pi[z] ^ 1) for z in Tpts), g)


def screen_involution(c):
    g = c["graph"]
    m, k, NE, nf, A, F, flip, idx = build(c)

    def fv(a, b):
        return idx[(a, b) if a < b else (b, a)]

    mu, nu, phi = c["mu"], c["nu"], c["phi"]
    bases = [tuple(sorted(int(v) for v in kk)) for kk in c["K"]]
    for e0, g0 in bases:
        for e, lg in ((e0, g0), (g0, e0)):
            for p in (2 * e, 2 * e + 1):
                for y in (2 * lg, 2 * lg + 1):
                    screen_instance(g, m, k, NE, nf, F, fv, mu, nu, phi, e, lg, p, y)


def write_outputs(graph, stem, outdir):
    graphs = sorted(set(INST) | set(EMPTY) | set(SKIPPED))
    res = {
        "pkl": PKL,
        "graph_filter": graph,
        "instances": dict(INST),
        "empty_Tpts": dict(EMPTY),
        "skipped_after_check_failure": dict(SKIPPED),
        "booleans": {nm: {gg: dict(cn) for gg, cn in gd.items()} for nm, gd in sorted(BOOLS.items())},
        "per_u": {nm: {gg: dict(cn) for gg, cn in gd.items()} for nm, gd in sorted(PER_U.items())},
    }
    with open(os.path.join(outdir, stem + ".json"), "w") as fh:
        json.dump(res, fh, indent=1, sort_keys=True)

    L = []
    L.append(f"P2 screen: graphs={graphs} filter={graph}")
    L.append("Interpretation: z2 = sigma(z), w = iy^-1(z); see module docstring.")
    L.append("== instances per graph (screened = instances - empty - skipped)")
    for gg in graphs:
        n = INST[gg]
        L.append(f"  {gg}: instances={n} empty_Tpts={EMPTY[gg]} skipped={SKIPPED[gg]} "
                 f"screened={n - EMPTY[gg] - SKIPPED[gg]}")
    L.append("== failed checks and disagreements (any False on check: or agree:)")
    failed = []
    for nm, gd in sorted(BOOLS.items()):
        if nm.startswith("check:") or nm.startswith("agree:"):
            for gg in graphs:
                nf_ = gd[gg]["False"] if gg in gd else 0
                if nf_:
                    failed.append(f"  {nm} | {gg}: False={nf_}")
    L.extend(failed if failed else ["  none"])
    L.append("== booleans (True/False counts per graph)")
    for nm, gd in sorted(BOOLS.items()):
        L.append(f"  {nm}")
        for gg in graphs:
            cn = gd.get(gg, Counter())
            L.append(f"    {gg}: True={cn['True']} False={cn['False']}")
    L.append("== per-u counts")
    for nm, gd in sorted(PER_U.items()):
        L.append(f"  {nm}")
        for gg in graphs:
            cn = gd.get(gg, Counter())
            body = ", ".join(f"{kk}: {vv}" for kk, vv in sorted(cn.items())) or "(none)"
            L.append(f"    {gg}: {body}")
    with open(os.path.join(outdir, stem + ".out"), "w") as fh:
        fh.write("\n".join(L) + "\n")
    print("\n".join(L))


def main():
    argv = sys.argv[1:]
    graph = argv[0] if argv and argv[0] != "all" else None
    outdir = argv[1] if len(argv) > 1 else DEFAULT_OUT
    os.makedirs(outdir, exist_ok=True)
    data = pickle.load(open(PKL, "rb"))
    assert len(data) == 363
    if graph is not None:
        data = [c for c in data if c["graph"] == graph]
        assert data, f"unknown graph {graph!r}"
    stem = "p2_screen" if graph is None else "p2_" + graph.replace("'", "prime")
    for c in data:
        screen_involution(c)
    write_outputs(graph, stem, outdir)


if __name__ == "__main__":
    main()
