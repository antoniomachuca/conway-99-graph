"""Trace formulas, commutator relations, and algebraic interactions of M and S.

Under `Z2Quotient.QuotientSystem` (Q, S), M is the mate involution matrix
swapping 2c <-> 2c+1 for c in 0..binom(m, 2)-1.
For Conway (k=14, m=7): no = 42 orbits, M is 42x42.
Under K = empty, Q(o, mate o) <= 1, so row kind 2 is absent.

This script implements:
1. Matrix definitions and spectrum of M, [S, M], {S, M}, S' = M S M.
2. Exact algebraic trace identities for tr(S^n M), tr((S M)^n), tr([S, M]^2), tr({S, M}^2).
3. Eigenspace analysis on W = ker G.
4. Validation and screening on all 363 control involutions (Paley(9), BvLS, Gamma', Gamma3, Gamma4).
5. Explicit classification of k-general vs k=14-specific identities.

Status: EXPLORED (computational and algebraic investigation).
"""
import math
import os
import sys
from collections import Counter
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS_DIR = os.path.dirname(HERE)
sys.path.insert(0, SCRIPTS_DIR)

import z2_sparse_ctl as sctl
import z2_quotient_cnf as zq


def build_M(no):
    """Build mate involution permutation matrix M swapping 2c <-> 2c+1."""
    M = np.zeros((no, no), dtype=int)
    for c in range(no // 2):
        M[2 * c, 2 * c + 1] = 1
        M[2 * c + 1, 2 * c] = 1
    return M


def conway_system_matrices():
    """Load Conway k=14 data (m=7, no=42)."""
    d = zq.conway_data()
    G = np.array(d["G"], dtype=int)
    g = np.array(d["g"], dtype=int)
    E = np.array(d["E"], dtype=int)
    Mq = np.array(d["Mq"], dtype=int)
    M = build_M(42)
    return dict(k=14, m=7, no=42, G=G, g=g, E=E, Mq=Mq, M=M)


def analyze_algebra_conway():
    """Perform structural algebraic analysis on Conway data (k=14, m=7)."""
    data = conway_system_matrices()
    M, G, g, Mq = data["M"], data["G"], data["g"], data["Mq"]
    m, no = data["m"], data["no"]

    results = {}

    # Basic M properties
    results["M_symm"] = np.array_equal(M, M.T)
    results["M_involution"] = np.array_equal(M @ M, np.eye(no, dtype=int))
    results["tr_M"] = int(np.trace(M))
    eigs_M = np.linalg.eigvalsh(M.astype(float))
    results["M_eigs"] = {1: int(np.sum(np.isclose(eigs_M, 1.0))), -1: int(np.sum(np.isclose(eigs_M, -1.0)))}

    # Mq interaction
    results["M_Mq_commutes"] = np.array_equal(M @ Mq, Mq @ M)
    results["M_Mq_eq_Mq"] = np.array_equal(M @ Mq, Mq)

    # G interaction
    results["G_mate_diag"] = [int(G[o, o ^ 1]) for o in range(no)]
    results["all_G_mate_zero"] = all(v == 0 for v in results["G_mate_diag"])
    results["M_G_commutes"] = np.array_equal(M @ G, G @ M)
    results["MGM_eq_G"] = np.array_equal(M @ G @ M, G)

    # Action of M on U = span(g_i)
    # Note: ||g_i||^2 = 2(m-1) = 12 for all i=0..6
    U_basis = g / np.sqrt(2.0 * (m - 1))
    M_in_U = U_basis @ M @ U_basis.T
    results["M_in_U_diag"] = np.allclose(M_in_U, np.diag(np.diagonal(M_in_U)))
    results["M_in_U_eigenvalues"] = [round(float(M_in_U[i, i]), 4) for i in range(m)]

    # Projectors
    PU = G / (2.0 * (m - 1))
    PW = np.eye(no) - PU
    results["PU_is_projector"] = np.allclose(PU @ PU, PU)
    results["PW_is_projector"] = np.allclose(PW @ PW, PW)
    results["dim_W"] = round(float(np.trace(PW)))

    # Compression MW = PW M PW
    MW = PW @ M @ PW
    results["tr_MW"] = float(np.trace(MW))
    eigs_MW = np.linalg.eigvalsh(MW)
    w_eigs = [round(float(ev), 4) for ev in eigs_MW if abs(ev) > 1e-4]
    results["MW_spectrum_on_W"] = dict(Counter(w_eigs))

    return results


def check_single_system(Q, S, d, graph_name="", involution_idx=0):
    """Exhaustive algebraic checks on a single (Q, S) instance."""
    k, m, no = d["k"], d["m"], d["no"]
    G = np.array(d["G"], dtype=int)
    Mq = np.array(d["Mq"], dtype=int)
    M = build_M(no)
    S = np.array(S, dtype=int)
    Q = np.array(Q, dtype=int)

    out = {}

    # 1. Mate values S(o, mate o)
    s_mate = [int(S[o, o ^ 1]) for o in range(no)]
    q_mate = [int(Q[o, o ^ 1]) for o in range(no)]

    # Check S(o, mate o) != 0 iff Q(o, mate o) == 1
    out["S_mate_iff_Q1"] = all((s != 0) == (q == 1) for s, q in zip(s_mate, q_mate))

    # Trace of SM
    tr_SM = int(np.trace(S @ M))
    expected_tr_SM = 2 * sum(S[2 * c, 2 * c + 1] for c in range(no // 2))
    out["tr_SM"] = tr_SM
    out["tr_SM_formula_match"] = (tr_SM == expected_tr_SM)

    # 2. G(o, mate o) == 0
    out["G_mate_all_zero"] = all(G[o, o ^ 1] == 0 for o in range(no))

    # 3. Higher traces: tr(S^2 M), tr(S^3 M)
    S2 = S @ S
    S3 = S2 @ S
    tr_S2M = int(np.trace(S2 @ M))
    tr_S3M = int(np.trace(S3 @ M))

    # Identity: (S^2)_(o, mate o) = - S_(o, mate o)
    entrywise_S2M = all(S2[o, o ^ 1] == -S[o, o ^ 1] for o in range(no))
    out["entrywise_S2M_opp_SM"] = entrywise_S2M

    # Identity: tr(S^2 M) + tr(S M) == 0
    out["tr_S2M_plus_tr_SM_zero"] = (tr_S2M + tr_SM == 0)

    # Identity: tr(S^3 M) == (k - 1) * tr(S M)
    out["tr_S3M_formula_match"] = (tr_S3M == (k - 1) * tr_SM)

    # 4. Traces of (SM)^2, (SM)^3, (SM)^4
    SM = S @ M
    SM2 = SM @ SM
    SM3 = SM2 @ SM
    SM4 = SM2 @ SM2
    tr_SM2 = int(np.trace(SM2))
    tr_SM3 = int(np.trace(SM3))
    tr_SM4 = int(np.trace(SM4))
    out["tr_SM2"] = tr_SM2
    out["tr_SM3"] = tr_SM3
    out["tr_SM4"] = tr_SM4

    # 5. Commutator [S, M] and Anti-commutator {S, M}
    comm = S @ M - M @ S
    acomm = S @ M + M @ S

    out["comm_skew"] = np.array_equal(comm, -comm.T)
    out["acomm_symm"] = np.array_equal(acomm, acomm.T)
    out["comm_diag_zero"] = all(comm[i, i] == 0 for i in range(no))
    out["acomm_diag_eq_2SM"] = all(acomm[i, i] == 2 * S[i, i ^ 1] for i in range(no))

    tr_comm2 = int(np.trace(comm @ comm))
    tr_acomm2 = int(np.trace(acomm @ acomm))
    tr_S2 = int(np.trace(S2))
    expected_tr_S2 = 2 * (m - 2) * m * (m - 1)

    out["tr_S2"] = tr_S2
    out["expected_tr_S2"] = expected_tr_S2
    out["tr_S2_formula_match"] = (tr_S2 == expected_tr_S2)

    # Fundamental operator identities:
    # tr([S, M]^2) + tr({S, M}^2) == 4 tr((SM)^2)
    # tr({S, M}^2) - tr([S, M]^2) == 4 tr(S^2)
    out["comm_sum_identity"] = (tr_comm2 + tr_acomm2 == 4 * tr_SM2)
    out["comm_diff_identity"] = (tr_acomm2 - tr_comm2 == 4 * tr_S2)
    out["tr_comm2_formula"] = (tr_comm2 == 2 * tr_SM2 - 2 * tr_S2)
    out["tr_acomm2_formula"] = (tr_acomm2 == 2 * tr_SM2 + 2 * tr_S2)

    # Bounds: -tr(S^2) <= tr((SM)^2) <= tr(S^2)
    out["tr_SM2_bounded"] = (-tr_S2 <= tr_SM2 <= tr_S2)

    # 6. Conjugate matrix S' = M S M
    S_prime = M @ S @ M
    out["S_prime_symm"] = np.array_equal(S_prime, S_prime.T)
    out["S_prime_eigs_match"] = np.allclose(np.sort(np.linalg.eigvals(S)), np.sort(np.linalg.eigvals(S_prime)))

    # Frobenius inner product <S, S'>_F == tr((SM)^2)
    frobenius_inner = int(np.sum(S * S_prime))
    out["frobenius_inner_match"] = (frobenius_inner == tr_SM2)

    # 7. Projector onto W = ker G
    PU = G.astype(float) / (2.0 * (m - 1))
    PW = np.eye(no) - PU
    out["tr_PW_M_PW_zero"] = abs(float(np.trace(PW @ M @ PW))) < 1e-9
    # Restriction tr_W(SM) == tr(SM)
    tr_W_SM = float(np.trace(PW @ S @ M @ PW))
    out["tr_W_SM_eq_tr_SM"] = abs(tr_W_SM - tr_SM) < 1e-9

    return out


def screen_all_controls():
    """Load and screen all 363 control involutions."""
    C = sctl.load()
    assert len(C) == 363, f"Expected 363 controls, got {len(C)}"

    summary = {
        "total": len(C),
        "by_graph": Counter(),
        "k_general_checks_passed": True,
        "failing_instances": [],
        "tr_SM_distribution": Counter(),
        "tr_SM2_distribution": Counter(),
        "tr_SM3_distribution": Counter(),
        "tr_S2_by_graph": {},
        "row_kinds_by_graph": {},
    }

    kinds_by_graph = {}

    for idx, c in enumerate(C):
        gname = c["graph"]
        summary["by_graph"][gname] += 1
        kinds = [k[0] for k in c["kinds"]]
        kinds_by_graph.setdefault(gname, Counter()).update(kinds)

        res = check_single_system(c["Q"], c["S"], c["d"], graph_name=gname, involution_idx=idx)

        # Record distributions
        summary["tr_SM_distribution"][(gname, res["tr_SM"])] += 1
        summary["tr_SM2_distribution"][(gname, res["tr_SM2"])] += 1
        summary["tr_SM3_distribution"][(gname, res["tr_SM3"])] += 1
        summary["tr_S2_by_graph"][gname] = res["tr_S2"]

        # Universal checks
        univ_checks = [
            res["S_mate_iff_Q1"],
            res["tr_SM_formula_match"],
            res["G_mate_all_zero"],
            res["entrywise_S2M_opp_SM"],
            res["tr_S2M_plus_tr_SM_zero"],
            res["tr_S3M_formula_match"],
            res["comm_skew"],
            res["acomm_symm"],
            res["comm_diag_zero"],
            res["acomm_diag_eq_2SM"],
            res["tr_S2_formula_match"],
            res["comm_sum_identity"],
            res["comm_diff_identity"],
            res["tr_comm2_formula"],
            res["tr_acomm2_formula"],
            res["tr_SM2_bounded"],
            res["S_prime_symm"],
            res["S_prime_eigs_match"],
            res["frobenius_inner_match"],
            res["tr_PW_M_PW_zero"],
            res["tr_W_SM_eq_tr_SM"],
        ]

        if not all(univ_checks):
            summary["k_general_checks_passed"] = False
            summary["failing_instances"].append((idx, gname))

    summary["row_kinds_by_graph"] = {g: dict(cnt) for g, cnt in kinds_by_graph.items()}
    return summary


def run_probe():
    """Main CLI entrypoint for running the probe and printing formatted findings."""
    print("=" * 80)
    print("Z2 K=EMPTY ALGEBRA & TRACE-COMMUTATOR PROBE")
    print("=" * 80)

    print("\n--- [PART 1] CONWAY k=14 ALGEBRAIC STRUCTURE ---")
    conway_res = analyze_algebra_conway()
    for k, v in conway_res.items():
        print(f"  {k:28s}: {v}")

    print("\n--- [PART 2] 363 CONTROL SCREENING ---")
    ctl_res = screen_all_controls()
    print(f"  Total controls screened    : {ctl_res['total']}")
    print(f"  Breakdown by graph         : {dict(ctl_res['by_graph'])}")
    print(f"  All k-general checks passed: {ctl_res['k_general_checks_passed']}")
    if not ctl_res["k_general_checks_passed"]:
        print(f"  FAILURES DETECTED          : {ctl_res['failing_instances']}")

    print("\n--- [PART 3] TRACE DISTRIBUTIONS ON CONTROLS ---")
    print("  tr(S^2) by graph:")
    for gname, val in ctl_res["tr_S2_by_graph"].items():
        print(f"    {gname:10s}: {val}")

    print("\n  tr(S M) distribution:")
    for k, v in sorted(ctl_res["tr_SM_distribution"].items()):
        print(f"    {k}: {v}")

    print("\n  tr((S M)^2) distribution:")
    for k, v in sorted(ctl_res["tr_SM2_distribution"].items()):
        print(f"    {k}: {v}")

    print("\n  tr((S M)^3) distribution:")
    for k, v in sorted(ctl_res["tr_SM3_distribution"].items()):
        print(f"    {k}: {v}")

    print("\n  Row kinds distribution across graphs:")
    for gname, kinds in ctl_res["row_kinds_by_graph"].items():
        print(f"    {gname:10s}: {kinds}")

    print("\n" + "=" * 80)
    print("PROBE EXECUTION COMPLETE")
    print("=" * 80)


if __name__ == "__main__":
    run_probe()
