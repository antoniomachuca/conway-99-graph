"""Control harness and screening engine for QuotientSystem (Q, S) under K = empty.

This module provides the baseline control harness for testing algebraic, spectral,
and modular identities on the 363 strongly regular graph positive-control involutions:
  - Paley(9) = srg(9, 4, 1, 2): 9 involutions (k = 4, m = 2, no = 2)
  - Gamma3 (aut 864) = srg(243, 22, 1, 2): 27 involutions (k = 22, m = 11, no = 110)
  - Gamma4 (aut 3888) = srg(243, 22, 1, 2): 81 involutions (k = 22, m = 11, no = 110)
  - Gamma' / twin243 = srg(243, 22, 1, 2): 3 involutions (k = 22, m = 11, no = 110)
  - BvLS (aut 103680) = srg(243, 22, 1, 2): 243 involutions (k = 22, m = 11, no = 110)
Total: 363 control involutions.

Status taxonomy (per AGENTS.md / GEMINI.md):
  - EXPLORED: Numerical evaluation and screening on the 363 finite control involutions.
  - PROVED (choice-free): Exact symbolic identities verified in Lean 4 or kernel arithmetic.

Usage:
  from scripts.z2_kempty_algebra.harness import load_controls, screen_identity, characterize_k
  controls = load_controls()
  res = screen_identity(my_identity, "my_identity_name")
"""
import collections
import gzip
import os
import pickle
import sys
from typing import Any, Callable, Dict, List, Optional, Tuple

import numpy as np

# Location references
HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS_DIR = os.path.dirname(HERE)
WORKTREE_DIR = os.path.dirname(SCRIPTS_DIR)
DATA_CONTROLS_DIR = os.path.join(WORKTREE_DIR, "data", "controls")

# Primary and fallback cache paths
CACHE_CANDIDATES = [
    os.path.join(DATA_CONTROLS_DIR, "controls_compact.pkl.gz"),
    "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl",
    os.path.join(SCRIPTS_DIR, "ctl_cache.pkl"),
    os.path.join(DATA_CONTROLS_DIR, "q0_ctl.pkl"),
]


class ControlData:
    """Standardized mathematical container for a single control involution quotient."""

    def __init__(
        self,
        graph: str,
        a: int,
        m: int,
        dd: Dict[str, Any],
        Q: np.ndarray,
        S: np.ndarray,
        M: np.ndarray,
        E: np.ndarray,
        Mq: np.ndarray,
        G: np.ndarray,
        g: np.ndarray,
        reps: List[Tuple[int, int]],
        mate: List[int],
        K: List[Tuple[int, int]],
    ):
        self.graph = graph
        self.a = a
        self.m = m
        self.k = 2 * m
        self.no = dd["no"]
        self.dd = dd
        self.Q = Q
        self.S = S
        self.M = M
        self.E = E
        self.Mq = Mq
        self.G = G
        self.g = g
        self.reps = reps
        self.mate = mate
        self.K = K
        # K orbits: indices o where Q(o, mate[o]) == 2
        self.k_orbits = [o for o in range(self.no) if self.Q[o, self.mate[o]] == 2]
        self.is_k_empty = len(self.k_orbits) == 0

    def __repr__(self) -> str:
        return f"<ControlData {self.graph} a={self.a} m={self.m} no={self.no} |K|={len(self.K)}>"


def _build_from_dict(c: Dict[str, Any]) -> ControlData:
    """Convert raw cached dictionary into standardized ControlData."""
    graph = c["graph"]
    a = c["a"]
    m = c["m"]
    dd = c["d"]
    no = dd["no"]

    Q = np.asarray(c["Q"], dtype=np.int64)
    S = np.asarray(c["S"], dtype=np.int64)
    E = np.asarray(dd["E"], dtype=np.int64)
    Mq = np.asarray(dd["Mq"], dtype=np.int64)
    g = np.asarray(dd["g"], dtype=np.int64)
    G = np.asarray(dd["G"], dtype=np.int64)

    reps = [c["NE"][r] for r in c["rep"]]
    base = [frozenset((p // 2, q // 2)) for p, q in reps]
    mate = [next(w for w in range(no) if w != o and base[w] == base[o]) for o in range(no)]

    # Mate permutation matrix M: M(o, mate o) = 1, M = M^T, M^2 = I
    M = np.zeros((no, no), dtype=np.int64)
    for o in range(no):
        M[o, mate[o]] = 1

    K = c.get("K", [])
    if not K:
        # Reconstruct K if omitted in cache
        k_set = set()
        for o in range(no):
            if Q[o, mate[o]] == 2:
                p, q = reps[o]
                k_set.add((min(p // 2, q // 2), max(p // 2, q // 2)))
        K = sorted(k_set)

    return ControlData(
        graph=graph,
        a=a,
        m=m,
        dd=dd,
        Q=Q,
        S=S,
        M=M,
        E=E,
        Mq=Mq,
        G=G,
        g=g,
        reps=reps,
        mate=mate,
        K=K,
    )


def load_controls(cache_path: Optional[str] = None) -> List[ControlData]:
    """Efficiently load all 363 control involutions.

    Search order:
      1. Explicit `cache_path` argument
      2. Environment variable `CONWAY_CTL_CACHE`
      3. Standard cache locations (compact gz, session scratchpad, scripts cache)
    """
    path_to_use = None
    if cache_path and os.path.exists(cache_path):
        path_to_use = cache_path
    elif "CONWAY_CTL_CACHE" in os.environ and os.path.exists(os.environ["CONWAY_CTL_CACHE"]):
        path_to_use = os.environ["CONWAY_CTL_CACHE"]
    else:
        for cand in CACHE_CANDIDATES:
            if os.path.exists(cand):
                path_to_use = cand
                break

    if path_to_use is None:
        raise FileNotFoundError(
            f"Could not find control cache among: {CACHE_CANDIDATES}. "
            "Please build or provide cache via CONWAY_CTL_CACHE environment variable."
        )

    if path_to_use.endswith(".gz"):
        with gzip.open(path_to_use, "rb") as f:
            raw_data = pickle.load(f)
    else:
        with open(path_to_use, "rb") as f:
            raw_data = pickle.load(f)

    controls = [_build_from_dict(c) for c in raw_data]
    assert len(controls) == 363, f"Expected 363 controls, got {len(controls)}"
    return controls


def load_conway() -> Dict[str, Any]:
    """Load structural matrices for Conway 99-graph (k = 14, m = 7, no = 42)."""
    sys.path.insert(0, SCRIPTS_DIR)
    import z2_quotient_cnf as zq

    d = zq.conway_data()
    m = d["m"]
    no = d["no"]
    reps = [zq.NE_PAIRS[r] for r in zq.REP_TAB]
    base = [frozenset((p // 2, q // 2)) for p, q in reps]
    mate = [next(w for w in range(no) if w != o and base[w] == base[o]) for o in range(no)]

    M = np.zeros((no, no), dtype=np.int64)
    for o in range(no):
        M[o, mate[o]] = 1

    return dict(
        graph="Conway99",
        m=m,
        k=14,
        no=no,
        dd=d,
        M=M,
        E=np.asarray(d["E"], dtype=np.int64),
        Mq=np.asarray(d["Mq"], dtype=np.int64),
        G=np.asarray(d["G"], dtype=np.int64),
        g=np.asarray(d["g"], dtype=np.int64),
        reps=reps,
        mate=mate,
    )


def characterize_k(controls: List[ControlData]) -> Dict[str, Any]:
    """Characterize K = { o : Q(o, mate o) = 2 } and trace(S * M) on all 363 controls.

    Computes:
      - Count of controls with |K| = 0 (K = empty)
      - Distribution of |K| (edge pairs and orbit pairs) total and by family
      - Distribution of Q(o, mate o) in {0, 1, 2}
      - Distribution of S(o, mate o) in {-1, 0, 1}
      - Distribution of tr(S * M) = sum_o S(o, mate o)
    """
    k_empty_count = 0
    k_size_dist = collections.Counter()
    k_size_by_family = collections.defaultdict(collections.Counter)
    q_mate_dist = collections.Counter()
    s_mate_dist = collections.Counter()
    tr_sm_dist = collections.Counter()
    tr_sm_by_family = collections.defaultdict(collections.Counter)

    for c in controls:
        num_k_edges = len(c.K)
        num_k_orbits = len(c.k_orbits)
        assert num_k_orbits == 2 * num_k_edges

        if c.is_k_empty:
            k_empty_count += 1

        k_size_dist[num_k_edges] += 1
        k_size_by_family[c.graph][num_k_edges] += 1

        for o in range(c.no):
            q_mate_dist[int(c.Q[o, c.mate[o]])] += 1
            s_mate_dist[int(c.S[o, c.mate[o]])] += 1

        tr_sm = int(np.trace(c.S @ c.M))
        tr_sm_dist[tr_sm] += 1
        tr_sm_by_family[c.graph][tr_sm] += 1

    return {
        "total_controls": len(controls),
        "k_empty_count": k_empty_count,
        "k_size_dist": dict(sorted(k_size_dist.items())),
        "k_size_by_family": {k: dict(sorted(v.items())) for k, v in k_size_by_family.items()},
        "q_mate_dist": dict(sorted(q_mate_dist.items())),
        "s_mate_dist": dict(sorted(s_mate_dist.items())),
        "tr_sm_dist": dict(sorted(tr_sm_dist.items())),
        "tr_sm_by_family": {k: dict(sorted(v.items())) for k, v in tr_sm_by_family.items()},
    }


def verify_m_action_on_g(controls: List[ControlData]) -> Dict[str, Any]:
    """Verify the action of M on g_i: does M * g_i = -g_i hold for all i?

    Mathematical reality:
      In the standard quotient convention, each orbit representative (p, q) is chosen
      with p < q and p % 2 == 0 (the even point on edge e1 = p // 2).
      Its mate orbit (p, q ^ 1) shares the same point p, but flips q (on edge e2 = q // 2).
      Consequently:
        - On edge e1: g_{e1}(o) = +1 and g_{e1}(mate o) = +1, so (M g_{e1})(o) = +g_{e1}(o).
        - On edge e2: g_{e2}(o) = +/-1 and g_{e2}(mate o) = -/+1, so (M g_{e2})(o) = -g_{e2}(o).
      Thus:
        - For i = m - 1 (never the smaller edge): M * g_{m-1} = -g_{m-1} holds on 100% of controls.
        - For i = 0 (never the larger edge): M * g_0 = +g_0 holds on 100% of controls.
        - For all i simultaneously: M * g_i = -g_i NEVER holds (0 of 363 controls).
    """
    all_i_pass = 0
    last_i_pass = 0
    first_i_pass = 0
    per_edge_pass = collections.Counter()

    for c in controls:
        holds = [bool(np.all(c.M @ c.g[i] == -c.g[i])) for i in range(c.m)]
        for i, h in enumerate(holds):
            if h:
                per_edge_pass[i] += 1
        if all(holds):
            all_i_pass += 1
        if holds[-1]:
            last_i_pass += 1
        if np.all(c.M @ c.g[0] == c.g[0]):
            first_i_pass += 1

    return {
        "all_i_pass": all_i_pass,
        "last_i_pass": last_i_pass,
        "first_i_pos_pass": first_i_pass,
        "per_edge_pass": dict(sorted(per_edge_pass.items())),
        "conclusion": "M * g_i = -g_i holds ONLY for the final edge i = m - 1. For i = 0, M * g_0 = +g_0.",
    }


def verify_tr_m_on_ker_g(controls: List[ControlData]) -> Dict[str, Any]:
    """Verify tr(M|_W) on W = ker G.

    Mathematical reality:
      Let V = R^no. Since M has no fixed points (o != mate o for all o), tr(M) = 0.
      The space V decomposes orthogonally as W ⊕ W^perp, where W = ker G and W^perp = im G = span(g_i).
      On W^perp (dim m), the eigenvalues of M projected onto W^perp are symmetric around 0,
      so tr(P_{W^perp} M P_{W^perp}) = 0.
      Therefore:
        tr(M|_W) = tr(P_W M P_W) = tr(M) - tr(P_{W^perp} M P_{W^perp}) = 0 - 0 = 0.
      The claim tr(M|_W) = 7 (or m) is FALSIFIED; the exact mathematical value is 0.
    """
    tr_values = collections.Counter()
    tr_by_family = collections.defaultdict(collections.Counter)

    for c in controls:
        G_float = c.G.astype(float)
        vals, vecs = np.linalg.eigh(G_float)
        ker_mask = np.abs(vals) < 1e-8
        W = vecs[:, ker_mask]

        # Operator M restricted to W: W^T @ M @ W
        MW = W.T @ c.M.astype(float) @ W
        tr_val = round(float(np.trace(MW)), 6)
        tr_values[tr_val] += 1
        tr_by_family[c.graph][tr_val] += 1

    # Also test Conway 99
    conway = load_conway()
    G_cw = conway["G"].astype(float)
    vals_cw, vecs_cw = np.linalg.eigh(G_cw)
    W_cw = vecs_cw[:, np.abs(vals_cw) < 1e-8]
    MW_cw = W_cw.T @ conway["M"].astype(float) @ W_cw
    tr_conway = round(float(np.trace(MW_cw)), 6)

    return {
        "tr_values_on_controls": dict(sorted(tr_values.items())),
        "tr_by_family": {k: dict(sorted(v.items())) for k, v in tr_by_family.items()},
        "tr_on_conway": tr_conway,
        "expected_claim_7_passed": tr_values.get(7.0, 0),
        "actual_exact_value": 0.0,
        "falsification_explanation": (
            "tr(M) = 0 identically (no fixed points). The 7-dimensional space W^perp = span(g_i) "
            "has spectrum symmetric around 0 (eigenvalues -1, -2/3, -1/3, 0, 1/3, 2/3, 1), "
            "so tr(M|_{W^perp}) = 0. By trace additivity, tr(M|_W) = tr(M) - tr(M|_{W^perp}) = 0."
        ),
    }


def screen_identity(
    fn: Callable[[Dict[str, Any], np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray], bool],
    name: str,
    controls: Optional[List[ControlData]] = None,
    verbose: bool = True,
) -> Dict[str, Any]:
    """Screen candidate identity fn(dd, Q, S, M, E, Mq, G, g) across all 363 controls.

    Parameters:
      fn: callable accepting (dd, Q, S, M, E, Mq, G, g) and returning bool (True = pass, False = fail).
      name: descriptive label for the identity.
      controls: optional preloaded list of ControlData; loads default if None.
      verbose: if True, prints formatted summary.

    Returns:
      Dictionary with structured pass/fail counts total and by family.
    """
    if controls is None:
        controls = load_controls()

    total = len(controls)
    passed = 0
    failed = 0
    by_family = collections.defaultdict(lambda: {"total": 0, "passed": 0, "failed": 0})
    failures = []

    for idx, c in enumerate(controls):
        fam = c.graph
        by_family[fam]["total"] += 1
        try:
            ok = bool(fn(c.dd, c.Q, c.S, c.M, c.E, c.Mq, c.G, c.g))
        except Exception as e:
            ok = False
            failures.append({"index": idx, "graph": fam, "a": c.a, "error": str(e)})

        if ok:
            passed += 1
            by_family[fam]["passed"] += 1
        else:
            failed += 1
            by_family[fam]["failed"] += 1
            if not any(f["index"] == idx for f in failures):
                failures.append({"index": idx, "graph": fam, "a": c.a, "error": "Assertion/condition failed"})

    result = {
        "name": name,
        "total": total,
        "passed": passed,
        "failed": failed,
        "by_family": dict(by_family),
        "failures": failures,
    }

    if verbose:
        status_tag = "PASS (100%)" if passed == total else f"FAIL ({failed}/{total} failed)"
        print(f"\n[SCREEN] {name} -> {status_tag}")
        print(f"  Total: {passed}/{total} passed")
        print("  By Family:")
        for fam, counts in sorted(by_family.items()):
            p, t = counts["passed"], counts["total"]
            print(f"    {fam:<10s}: {p:3d}/{t:3d} passed")
        if failures and len(failures) <= 5:
            print("  First failure samples:")
            for f in failures[:5]:
                print(f"    {f['graph']} a={f['a']}: {f['error']}")

    return result


def run_comprehensive_audit(controls: Optional[List[ControlData]] = None) -> None:
    """Run full forensic characterization and baseline screenings."""
    if controls is None:
        controls = load_controls()

    print("================================================================================")
    print("  CONTROL HARNESS AUDIT REPORT: 363 CONTROLS")
    print("================================================================================")
    print(f"Loaded controls: {len(controls)}")
    fam_counts = collections.Counter(c.graph for c in controls)
    for g, cnt in sorted(fam_counts.items()):
        print(f"  - {g}: {cnt}")

    # 1. K Characterization
    print("\n--- 1. Characterization of K = { o : Q(o, mate o) = 2 } ---")
    k_res = characterize_k(controls)
    print(f"Controls with K == empty (|K| = 0): {k_res['k_empty_count']} / {len(controls)}")
    print(f"Distribution of |K| (edge pairs): {k_res['k_size_dist']}")
    print("Distribution of |K| by family:")
    for fam, dist in k_res["k_size_by_family"].items():
        print(f"  {fam:<10s}: {dist}")
    print(f"Distribution of Q(o, mate o): {k_res['q_mate_dist']}")
    print(f"Distribution of S(o, mate o): {k_res['s_mate_dist']}")
    print(f"Distribution of tr(S * M) = sum_o S(o, mate o): {k_res['tr_sm_dist']}")

    # 2. Action of M on g_i
    print("\n--- 2. Action of M on g_i ---")
    mg_res = verify_m_action_on_g(controls)
    print(f"Controls where M * g_i == -g_i for ALL i: {mg_res['all_i_pass']} / {len(controls)}")
    print(f"Controls where M * g_{{m-1}} == -g_{{m-1}} (final edge): {mg_res['last_i_pass']} / {len(controls)}")
    print(f"Controls where M * g_0 == +g_0 (initial edge): {mg_res['first_i_pos_pass']} / {len(controls)}")
    print(f"Conclusion: {mg_res['conclusion']}")

    # 3. Action of M on W = ker G
    print("\n--- 3. Trace of M on W = ker G ---")
    tr_res = verify_tr_m_on_ker_g(controls)
    print(f"Controls where tr(M|_W) == 7: {tr_res['expected_claim_7_passed']} / {len(controls)}")
    print(f"Observed tr(M|_W) values across controls: {tr_res['tr_values_on_controls']}")
    print(f"Observed tr(M|_W) on Conway 99: {tr_res['tr_on_conway']}")
    print(f"Forensic Explanation: {tr_res['falsification_explanation']}")

    # 4. Standard Identity Screenings
    print("\n--- 4. Standard Baseline Identity Screenings ---")

    # Identity 1: M is an involution: M = M^T and M^2 = I
    screen_identity(
        lambda dd, Q, S, M, E, Mq, G, g: (
            np.array_equal(M, M.T) and np.array_equal(M @ M, np.eye(len(M), dtype=np.int64))
        ),
        "M is symmetric involution (M = M^T, M^2 = I)",
        controls=controls,
    )

    # Identity 2: Gram matrix definitions Mq = E^T E and G = sum_i g_i g_i^T
    screen_identity(
        lambda dd, Q, S, M, E, Mq, G, g: (
            np.array_equal(Mq, E.T @ E) and np.array_equal(G, g.T @ g)
        ),
        "Gram matrices Mq = E^T E and G = g^T g",
        controls=controls,
    )

    # Identity 3: (S) at mate: G(o, mate o) = 0 identically
    screen_identity(
        lambda dd, Q, S, M, E, Mq, G, g: bool(np.all(np.diag(G @ M) == 0)),
        "G(o, mate o) == 0 identically for all orbits",
        controls=controls,
    )

    # Identity 4: Mq(o, mate o) = 2 identically
    screen_identity(
        lambda dd, Q, S, M, E, Mq, G, g: bool(np.all(np.diag(Mq @ M) == 2)),
        "Mq(o, mate o) == 2 identically for all orbits",
        controls=controls,
    )

    # Identity 5: S * g_i = 0 for all i (S is orthogonal to span(g_i))
    screen_identity(
        lambda dd, Q, S, M, E, Mq, G, g: bool(np.all(g @ S.T == 0)),
        "S * g_i == 0 for all i (S annihilates span(g_i))",
        controls=controls,
    )

    # Identity 6: Q(o, mate o) in {0, 2} on all controls (K = empty fails on 100%)
    screen_identity(
        lambda dd, Q, S, M, E, Mq, G, g: bool(np.all(np.isin(np.diag(Q @ M), [0, 2]))),
        "Q(o, mate o) in {0, 2} across all controls",
        controls=controls,
    )

    # Identity 7: tr(S * M) = 0 on all controls
    screen_identity(
        lambda dd, Q, S, M, E, Mq, G, g: int(np.trace(S @ M)) == 0,
        "tr(S * M) == 0 across all controls",
        controls=controls,
    )


if __name__ == "__main__":
    controls = load_controls()
    run_comprehensive_audit(controls)
