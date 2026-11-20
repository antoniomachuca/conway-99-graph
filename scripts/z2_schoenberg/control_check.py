"""Task 2 of prompt 33: formula vs actual eigenvectors on the controls.

EXPLORED tool.  No solvers.  Usage (through run_child.py):

  python3 -I scripts/z2_schoenberg/control_check.py params
  python3 -I scripts/z2_schoenberg/control_check.py sample Gamma3
  python3 -I scripts/z2_schoenberg/control_check.py graph Gamma3

`graph` checks every root a and every matching edge e in N(a): the exact
rational formula Gram (evaluated in float) against the Gram obtained from a
numerical eigendecomposition of the actual adjacency matrix, and the
smallest eigenvalue of G_t^{(n')}(G_S) for t = 1..10 in both eigenspaces.
Writes a JSON summary under ~/conway_scratch/schoenberg_20261031/.
"""
import json
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))  # scripts/
import numpy as np  # noqa: E402
import schoenberg as sch  # noqa: E402
import z2_nontwin_controls as ctl  # noqa: E402

OUTDIR = os.path.expanduser("~/conway_scratch/schoenberg_20261031")
GRAPHS = {"BvLS": "bvls243", "Gamma3": "gamma3_aut864", "Gamma4": "gamma4_aut3888"}


def params():
    for n, k in ((99, 14), (243, 22)):
        specs = sch.srg_eigenspaces(n, k)
        print(f"srg({n},{k},1,2)")
        for spec in specs:
            rr = sch.root_rank_data(spec, k)
            pd = sch.projection_data(spec, k)
            nprime = spec["mult"] - k  # root rank is k, not k+1 (note 40)
            print(f"  theta={spec['theta']} mult={spec['mult']} "
                  f"alpha={spec['alpha']} beta={spec['beta']} "
                  f"E=aI+bJ+cA a={spec['a']} b={spec['b']} c={spec['c']}")
            print(f"    root Gram: lam-={rr['lam_minus']} lam+0={rr['lam_plus0']} "
                  f"2x2det={rr['two_by_two_det']} -> rank {k} of {k + 1}, n'={nprime}")
            print(f"    C_N^-1: A={pd['A']} B={pd['B']} C={pd['C']} "
                  f"Qww={pd['qww']} D={pd['D']}")


def load(name):
    d = os.path.join(os.path.dirname(os.path.dirname(HERE)), "data", "controls")
    adj, _gens = ctl.load_graph(d, GRAPHS[name])
    ks, lam, mu = ctl.srg_params(adj)
    assert ks == {22} and lam == {1} and mu == {2}, (ks, lam, mu)
    return adj


def eigenspaces(adj):
    n = len(adj)
    A = np.zeros((n, n))
    for x in range(n):
        for y in adj[x]:
            A[x, y] = 1.0
    vals, vecs = np.linalg.eigh(A)
    specs = sch.srg_eigenspaces(n, 22)
    out = []
    for spec in specs:
        cols = [i for i, v in enumerate(vals) if abs(v - float(spec["theta"])) < 1e-6]
        assert len(cols) == spec["mult"], (spec["theta"], len(cols))
        out.append((spec, vecs[:, cols]))
    return out


def actual_far_gram(U, loc, a, spec, k):
    """Renormalised projected Gram of all far vertices; also root rank and D."""
    roots = [a] + loc.N
    UR = U[roots, :]
    _uc, sv, vt = np.linalg.svd(UR, full_matrices=False)
    rank = int(sum(1 for x in sv if x > 1e-8))
    basis = vt[:rank]
    UF = U[loc.far, :]
    proj = UF - (UF @ basis.T) @ basis
    norms = np.linalg.norm(proj, axis=1)
    gram = (proj @ proj.T) / np.outer(norms, norms)
    dvals = norms ** 2 / (spec["mult"] / len(U))
    return gram, rank, float(np.max(np.abs(dvals - float(spec_D(spec, k))))), \
        float(np.min(dvals)), float(np.max(dvals))


def spec_D(spec, k):
    return sch.projection_data(spec, k)["D"]


def control_roots(name):
    """Distinct fixed roots of the control involutions (controls_compact)."""
    import gzip
    import pickle
    path = os.path.join(os.path.dirname(os.path.dirname(HERE)),
                        "data", "controls", "controls_compact.pkl.gz")
    with gzip.open(path, "rb") as fh:
        data = pickle.load(fh)
    return sorted({int(x["a"]) for x in data if x["graph"] == name})


def bare_stats(name):
    """At every root (no involution assumed): does (mu_p, nu_tilde) suffice?

    Counts stars where mu_{p'} != t mu_p t or nu_tilde is not an involution.
    These are the stars where the reduced formula needs the extra data
    (mu_{p'}, the cross bijection) beyond (mu_p, nu_tilde_p).
    """
    adj = load(name)
    bad_conj = bad_nu = stars = 0
    for a in range(len(adj)):
        loc = sch.LocalStar(adj, a)
        for edge in loc.edges:
            _S, _mu, _nu, checks, _p = loc.star(edge)
            stars += 1
            bad_conj += 0 if checks["mu_conj"] else 1
            bad_nu += 0 if checks["nu_involution"] else 1
    out = {"graph": name, "stars_all_roots": stars,
           "mu_conj_fails": bad_conj, "nu_involution_fails": bad_nu}
    print(json.dumps(out), flush=True)
    return out


def run_graph(name, roots_list=None, exact_first=False, tag_suffix=""):
    t0 = time.time()
    adj = load(name)
    n = len(adj)
    k = 22
    eig = eigenspaces(adj)
    far_index = {}
    summary = {
        "graph": name, "n": n, "k": k, "roots_checked": 0, "stars_checked": 0,
        "derived_adj_mismatches": 0, "star_map_check_failures": 0,
        "max_gram_diff": 0.0, "max_D_diff": 0.0,
        "root_ranks": {}, "gegen": {},
    }
    for spec, _U in eig:
        summary["root_ranks"][str(spec["theta"])] = set()
        summary["gegen"][str(spec["theta"])] = {
            "nprime": spec["mult"] - k,
            "min_eig_by_t": [None] * 10,
            "neg_below_tol": 0,
        }
    roots = control_roots(name) if roots_list is None else roots_list
    summary["control_roots"] = len(roots)
    exact_done = False
    for a in roots:
        loc = sch.LocalStar(adj, a)
        per_theta = []
        for spec, U in eig:
            gram, rank, ddiff, dmin, dmax = actual_far_gram(U, loc, a, spec, k)
            per_theta.append((spec, gram))
            key = str(spec["theta"])
            summary["root_ranks"][key].add(rank)
            summary["max_D_diff"] = max(summary["max_D_diff"], ddiff)
        fidx = {w: i for i, w in enumerate(loc.far)}
        for edge in loc.edges:
            S, mu_side, nu_tilde, checks, _pos = loc.star(edge)
            if not all(checks.values()):
                summary["star_map_check_failures"] += 1
            # the reduced data (mu_p, nu_tilde_p) only, as in note 40
            mu_red = sch.reduced_mu_side(loc, mu_side)
            for i in range(len(S)):
                for j in range(i + 1, len(S)):
                    derived = sch.derived_adjacent(loc, S, mu_red, nu_tilde, i, j)
                    actual = S[j][2] in adj[S[i][2]]
                    if derived != actual:
                        summary["derived_adj_mismatches"] += 1
            idx = [fidx[vtx] for (_, _, vtx) in S]
            for spec, gram in per_theta:
                Gf = sch.formula_gram(loc, edge, S, mu_red, nu_tilde, spec,
                                      exact=False)
                Ga = gram[np.ix_(idx, idx)]
                diff = float(np.max(np.abs(np.asarray(Gf) - Ga)))
                summary["max_gram_diff"] = max(summary["max_gram_diff"], diff)
                if exact_first and not exact_done:
                    Ge = sch.formula_gram(loc, edge, S, mu_red, nu_tilde, spec,
                                          exact=True)
                    ediff = float(np.max(np.abs(np.asarray(Ge, dtype=float) - Ga)))
                    summary["exact_first_gram_diff"] = ediff
                    summary["exact_first_D"] = str(spec_D(spec, k))
                mins = sch.gegenbauer_min_eigs(Gf, spec["mult"] - k, 10)
                g = summary["gegen"][str(spec["theta"])]
                for t, mv in enumerate(mins):
                    cur = g["min_eig_by_t"][t]
                    g["min_eig_by_t"][t] = mv if cur is None else min(cur, mv)
                    if mv < -1e-8:
                        g["neg_below_tol"] += 1
            exact_done = True
            summary["stars_checked"] += 1
        summary["roots_checked"] += 1
    for key in summary["root_ranks"]:
        summary["root_ranks"][key] = sorted(summary["root_ranks"][key])
    summary["wall_s"] = round(time.time() - t0, 1)
    os.makedirs(OUTDIR, exist_ok=True)
    tag = name + tag_suffix
    with open(os.path.join(OUTDIR, f"control_{tag}.json"), "w") as fh:
        json.dump(summary, fh, indent=1)
    print(json.dumps(summary, indent=1), flush=True)
    return summary


def main():
    cmd = sys.argv[1]
    if cmd == "params":
        params()
    elif cmd == "sample":
        name = sys.argv[2]
        run_graph(name, roots_list=control_roots(name)[:2], exact_first=True,
                  tag_suffix="_sample")
    elif cmd == "graph":
        run_graph(sys.argv[2])
    elif cmd == "bare":
        bare_stats(sys.argv[2])
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
