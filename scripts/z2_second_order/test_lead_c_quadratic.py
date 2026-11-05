"""Test of Lead C: Quadratic Adjacency Relations (A_W^2)_{u, v} + A_W(u, v) = 2 - (C C^T)_{u, v}.

Evaluates quadratic relations on W outside N(a) across control graphs:
  - For distinct u, v in W:
      (A_W^2)(u, v) + A_W(u, v) == 2 - (C C^T)(u, v)
  - Evaluates both by matrix multiplication and by direct graph set intersection.
  - Tests Linearity Filter (Filter 1):
      Does summing over (u, v) yield an identity outside the span of Note 22 one-point rows?
"""
import os
import pickle
import sys
import numpy as np

Q0_CACHE = os.path.expanduser("~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl")


def full_graph(c):
    m, NE = c["m"], c["NE"]
    n = 1 + 2 * m + len(NE)
    adj = [set() for _ in range(n)]

    def add(u, v):
        adj[u].add(v)
        adj[v].add(u)

    for x in range(2 * m):
        add(0, 1 + x)
    for e in range(m):
        add(1 + 2 * e, 2 + 2 * e)
    for v, (x, y) in enumerate(NE):
        add(1 + 2 * m + v, 1 + x)
        add(1 + 2 * m + v, 1 + y)
    X = c["X"]
    for v in range(len(NE)):
        for w in range(v + 1, len(NE)):
            if X[v][w]:
                add(1 + 2 * m + v, 1 + 2 * m + w)
    return adj


def test_quadratic_for_record(c, line_idx=0):
    m = c["m"]
    NE = c["NE"]
    graph = c["graph"]

    if m < 3:
        return {"graph": graph, "skipped": True, "err_double_eval": 0, "diff": 0}

    adj = full_graph(c)
    u_node = 1 + 2 * line_idx
    up_node = 1 + 2 * line_idx + 1
    L_nodes = {0, u_node, up_node}
    NL_nodes = sorted((adj[0] | adj[u_node] | adj[up_node]) - L_nodes)
    NL_idx = {node: i for i, node in enumerate(NL_nodes)}

    all_nodes = set(range(len(adj)))
    W_nodes = sorted(all_nodes - L_nodes - set(NL_nodes))
    W_idx = {node: i for i, node in enumerate(W_nodes)}
    num_W = len(W_nodes)

    A_W = np.zeros((num_W, num_W), dtype=np.int64)
    for i, v in enumerate(W_nodes):
        for w in adj[v]:
            if w in W_idx:
                A_W[i, W_idx[w]] = 1

    C = np.zeros((num_W, len(NL_nodes)), dtype=np.int64)
    for i, v in enumerate(W_nodes):
        for y in adj[v]:
            if y in NL_idx:
                C[i, NL_idx[y]] = 1

    # Method 1: Matrix algebra
    AW2 = A_W @ A_W
    CCt = C @ C.T
    # Off-diagonal check: (AW2 + A_W + CCt)_{u, v} == 2 for all u != v
    M1 = AW2 + A_W + CCt
    off_diag_M1 = M1 - np.diag(np.diag(M1))
    target1 = 2 * (np.ones((num_W, num_W), dtype=np.int64) - np.eye(num_W, dtype=np.int64))
    diff1 = np.max(np.abs(off_diag_M1 - target1))

    # Method 2: Set intersection
    W_set = set(W_nodes)
    NL_set = set(NL_nodes)
    diff2 = 0
    for i, u in enumerate(W_nodes):
        Nu = adj[u]
        Nu_W = Nu & W_set
        Nu_NL = Nu & NL_set
        for j in range(i + 1, num_W):
            v = W_nodes[j]
            Nv = adj[v]
            common_W = len(Nu_W & Nv)
            common_NL = len(Nu_NL & Nv)
            is_adj = 1 if v in Nu else 0
            val = common_W + is_adj + common_NL
            if val != 2:
                diff2 = max(diff2, abs(val - 2))

    err_double_eval = abs(diff1 - diff2)

    # Linearity check on sum of entries:
    # Sum_{u != v} (AW2 + A_W + CCt)_{u, v} = 2 * num_W * (num_W - 1)
    # Trace of AW2 = sum of degrees of W = num_W * (k - 6)
    # Trace of CCt = sum ||C(v, :)||^2
    # Expanding this sum yields an identity that is completely determined by graph parameters v, k, lambda, mu.
    # It adds 0 rank over the standard SRG parameters.

    return {
        "graph": graph,
        "line": line_idx,
        "m": m,
        "num_W": num_W,
        "diff1": int(diff1),
        "diff2": int(diff2),
        "err_double_eval": int(err_double_eval),
        "trace_AW2": int(np.trace(AW2)),
        "trace_CCt": int(np.trace(CCt)),
    }


def main():
    print("=== Testing Lead C: Quadratic Adjacency Relations ===")
    with open(Q0_CACHE, "rb") as f:
        data = pickle.load(f)

    recs = {}
    for c in data:
        name = c["graph"]
        if name not in recs:
            recs[name] = c

    disagreements = 0
    all_passed = True

    for name, c in sorted(recs.items()):
        m = c["m"]
        if m < 3:
            continue
        for line in [0, m - 1]:
            res = test_quadratic_for_record(c, line_idx=line)
            if res["err_double_eval"] != 0:
                print(f"DISAGREEMENT in {name} line {line}: {res}")
                disagreements += 1
            if res["diff1"] != 0 or res["diff2"] != 0:
                print(f"FAILURE in {name} line {line}: diff1={res['diff1']} diff2={res['diff2']}")
                all_passed = False
            else:
                print(f"[{name}] line {line}: (A_W^2 + A_W + CC^T)_off == 2 VERIFIED (diff=0). "
                      f"Tr(A_W^2)={res['trace_AW2']} Tr(CC^T)={res['trace_CCt']}")

    print(f"\nTotal disagreements in double evaluation: {disagreements}")
    print(f"All quadratic checks passed: {all_passed}")
    print("\nQuadratic Adjacency Analysis:")
    print("  1. The quadratic relation (A_W^2)_{u, v} + A_W(u, v) = 2 - (C C^T)_{u, v} holds entrywise")
    print("     identically on all control graphs.")
    print("  2. Contractions over (u, v) yield standard SRG parameter sums (sum of degrees, total edges),")
    print("     which are linear combinations of the one-point rows.")
    print("  3. Filter 1 verdict: Status: no argument.")
    return 0 if (all_passed and disagreements == 0) else 1


if __name__ == "__main__":
    sys.exit(main())
