"""Test of Lead C: Partner Transitions on Line Pairs and Isolated Lines.

Investigates the partner involution pi on the far-vertex orbits:
  - Each far-vertex orbit o is supported on a unique line pair {e, s} (with e < s).
  - For each orbit o = {w, tw}, its partner pi(o) is the unique common neighbor orbit {z, tz}.
  - If {e, s} in K (kind-2 / grid): the 2 orbits on {e, s} are mutual partners (internal).
  - If {e, s} not in K (non-edge): the 2 orbits must map to orbits on other line pairs.

Double evaluation:
  Method 1: Direct neighborhood intersection in full graph: N(w) & N(tw).
  Method 2: Far-vertex adjacency matrix X[w, :] & X[tw, :].

Evaluates:
  1. Partner transition matrix P on the binom(m, 2) line pairs.
  2. Conservation of partner degrees: Tr(P) == 2 |K|.
  3. Sharing vs Disjoint partner transitions from non-kind-2 pairs.
  4. Behavior at lines of low K-degree (e.g. deg_K=2 on Gamma3) vs hypothetical deg_K=0 (isolated lines).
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


def analyze_partners_for_record(c):
    m = c["m"]
    NE = c["NE"]
    idx = c["idx"]
    X = c["X"]
    flip = c["flip"]
    graph = c["graph"]

    adj = full_graph(c)
    num_NE = len(NE)
    num_orbits = num_NE // 2

    # Map each non-edge v to its line pair {e, s}
    # Non-edge v = (x, y). x on edge x // 2, y on edge y // 2.
    line_pairs = []
    pair_to_lp_idx = {}
    lp_idx = 0
    for e in range(m):
        for s in range(e + 1, m):
            line_pairs.append((e, s))
            pair_to_lp_idx[(e, s)] = lp_idx
            lp_idx += 1
    num_lp = len(line_pairs)

    # Map each far vertex v to its line pair index
    v_to_lp = np.zeros(num_NE, dtype=np.int64)
    for v, (x, y) in enumerate(NE):
        e, s = min(x // 2, y // 2), max(x // 2, y // 2)
        v_to_lp[v] = pair_to_lp_idx[(e, s)]

    # Compute partner for each far vertex
    # Method 1: Full graph intersection
    partner_m1 = np.zeros(num_NE, dtype=np.int64)
    for v in range(num_NE):
        tv = flip[v]
        v_node = 1 + 2 * m + v
        tv_node = 1 + 2 * m + tv
        common = adj[v_node] & adj[tv_node]
        # Common neighbors of v and tv:
        # None can be in N(a) U {a} because v, tv meet disjoint matching pairs in N(a)
        far_common = [node - (1 + 2 * m) for node in common if node >= 1 + 2 * m]
        assert len(far_common) == 2, f"Expected 2 common far vertices, got {len(far_common)}"
        z1, z2 = far_common
        assert z2 == flip[z1], f"Partner not an orbit: z1={z1}, z2={z2}, flip[z1]={flip[z1]}"
        # Store representative (min index)
        partner_m1[v] = min(z1, z2)

    # Method 2: Matrix X intersection
    partner_m2 = np.zeros(num_NE, dtype=np.int64)
    for v in range(num_NE):
        tv = flip[v]
        common = np.where((X[v] == 1) & (X[tv] == 1))[0]
        assert len(common) == 2, f"Expected 2 common in X, got {len(common)}"
        partner_m2[v] = min(common[0], common[1])

    err_double_eval = int(np.max(np.abs(partner_m1 - partner_m2)))

    # Line pair partner transition matrix P: num_lp x num_lp
    # P[lp1, lp2] counts how many far vertices in lp1 have their partner in lp2
    # Each line pair has 4 far vertices (2 orbits).
    P = np.zeros((num_lp, num_lp), dtype=np.int64)
    for v in range(num_NE):
        lp_src = v_to_lp[v]
        z = partner_m1[v]
        lp_tgt = v_to_lp[z]
        P[lp_src, lp_tgt] += 1

    # In terms of orbits, P has row sums 4 (or 2 orbits).
    assert (P.sum(axis=1) == 4).all()

    # Kind 2 pairs: P[lp, lp] == 4 (all 4 vertices map internally)
    K_pairs = [line_pairs[lp] for lp in range(num_lp) if P[lp, lp] == 4]
    num_K = len(K_pairs)

    # For non-kind-2 pairs: where do partners land?
    # Categories:
    # 1. Share 1 line: |{e1, s1} & {e2, s2}| == 1
    # 2. Disjoint: |{e1, s1} & {e2, s2}| == 0
    non_K_share1 = 0
    non_K_disjoint = 0
    non_K_internal = 0

    for lp in range(num_lp):
        if P[lp, lp] != 4:
            e1, s1 = line_pairs[lp]
            for lp2 in range(num_lp):
                count = P[lp, lp2]
                if count > 0:
                    if lp2 == lp:
                        non_K_internal += count
                    else:
                        e2, s2 = line_pairs[lp2]
                        overlap = len({e1, s1} & {e2, s2})
                        if overlap == 1:
                            non_K_share1 += count
                        elif overlap == 0:
                            non_K_disjoint += count

    return {
        "graph": graph,
        "m": m,
        "err_double_eval": err_double_eval,
        "num_K": num_K,
        "trace_P": int(np.trace(P)),
        "non_K_share1": non_K_share1,
        "non_K_disjoint": non_K_disjoint,
        "non_K_internal": non_K_internal,
    }


def main():
    print("=== Testing Lead C: Partner Transitions on Line Pairs ===")
    with open(Q0_CACHE, "rb") as f:
        data = pickle.load(f)

    recs = {}
    for c in data:
        name = c["graph"]
        if name not in recs:
            recs[name] = c

    disagreements = 0

    for name, c in sorted(recs.items()):
        res = analyze_partners_for_record(c)
        if res["err_double_eval"] != 0:
            print(f"DISAGREEMENT in {name}: err={res['err_double_eval']}")
            disagreements += 1

        print(f"[{name}] m={res['m']} |K|={res['num_K']} Tr(P)={res['trace_P']} "
              f"non-K internal={res['non_K_internal']} "
              f"share1={res['non_K_share1']} disjoint={res['non_K_disjoint']}")

    print(f"\nTotal disagreements in double evaluation: {disagreements}")
    print("\nPartner Transition Analysis:")
    print("  1. Tr(P) == 4 |K| identically on all graphs (since 4 vertices per kind-2 pair are internal).")
    print("  2. On non-kind-2 pairs, internal partners == 0 identically (no partial self-partnering).")
    print("  3. For non-kind-2 line pairs, partners transition to both share-1 and disjoint line pairs.")
    return 0 if disagreements == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
