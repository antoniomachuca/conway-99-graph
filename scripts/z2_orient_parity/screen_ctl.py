"""Control screens for note 29 (Part 1 of SPEC_H1).
Input: q0_ctl.pkl (363 control involutions).
"""
import os
import pickle
import sys
from collections import Counter, defaultdict


def blocks_at(mu, nu, m, i):
    edges = [j for j in range(m) if j != i]
    par = {j: j for j in edges}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    for mm in (mu[2 * i], nu[2 * i]):
        for u, w in mm.items():
            a, b = find(u // 2), find(w // 2)
            if a != b:
                par[a] = b
    out = defaultdict(list)
    for j in edges:
        out[find(j)].append(j)
    return sorted(tuple(sorted(b)) for b in out.values())


def screen_graph(entries, graph_name, total_fails, fail_examples):
    n_pairs = 0
    block_type_dist = Counter()
    abz_counter = Counter()
    anchor_counter = Counter()
    law_o_counter = Counter()

    for idx, entry in enumerate(entries):
        m = entry["m"]
        mu = entry["mu"]
        nu = entry["nu"]
        NE = entry["NE"]
        rep = entry["rep"]
        d = entry["d"]
        Q = entry["Q"]
        reps = [NE[r] for r in rep]
        base = [frozenset((x // 2, y // 2)) for x, y in reps]
        mate = [next(w for w in range(d["no"]) if w != o and base[w] == base[o]) for o in range(d["no"])]
        base_to_Q = {base[o]: Q[o][mate[o]] for o in range(d["no"])}
        K_set = {tuple(sorted(c)) for c in entry["K"]}

        for e in range(m):
            n_pairs += 1
            A = set()
            B = set()
            Z = set()
            Kc = set()

            for s in range(m):
                if s == e:
                    continue
                tAo = (mu[2 * e][2 * s] == 2 * s + 1)
                tAi = (nu[2 * e][2 * s] == 2 * s + 1)

                # Consistency C-a
                for q in (2 * e, 2 * e + 1):
                    for x in (2 * s, 2 * s + 1):
                        if (mu[q][x] == (x ^ 1)) != tAo:
                            total_fails["C-a"] += 1
                            if len(fail_examples["C-a"]) < 5:
                                fail_examples["C-a"].append((graph_name, idx, e, s, "mu", q, x))
                        if (nu[q][x] == (x ^ 1)) != tAi:
                            total_fails["C-a"] += 1
                            if len(fail_examples["C-a"]) < 5:
                                fail_examples["C-a"].append((graph_name, idx, e, s, "nu", q, x))

                # Consistency C-b
                tAo_se = (mu[2 * s][2 * e] == 2 * e + 1)
                if tAi != tAo_se:
                    total_fails["C-b"] += 1
                    if len(fail_examples["C-b"]) < 5:
                        fail_examples["C-b"].append((graph_name, idx, e, s, tAi, tAo_se))

                # Consistency C-c
                q_base = base_to_Q[frozenset((e, s))]
                if q_base != int(tAo) + int(tAi):
                    total_fails["C-c"] += 1
                    if len(fail_examples["C-c"]) < 5:
                        fail_examples["C-c"].append((graph_name, idx, e, s, q_base, int(tAo) + int(tAi)))

                # Classes at e
                if tAo and not tAi:
                    A.add(s)
                elif tAi and not tAo:
                    B.add(s)
                elif not tAo and not tAi:
                    Z.add(s)
                else:
                    Kc.add(s)

            # Consistency C-d
            expected_Kc = {s for s in range(m) if s != e and (min(e, s), max(e, s)) in K_set}
            if Kc != expected_Kc:
                total_fails["C-d"] += 1
                if len(fail_examples["C-d"]) < 5:
                    fail_examples["C-d"].append((graph_name, idx, e, Kc, expected_Kc))

            blocks = blocks_at(mu, nu, m, e)

            # G1
            for q in (2 * e, 2 * e + 1):
                for u, w in mu[q].items():
                    if (u // 2 in A and w // 2 in B) or (u // 2 in B and w // 2 in A):
                        total_fails["G1"] += 1
                        if len(fail_examples["G1"]) < 5:
                            fail_examples["G1"].append((graph_name, idx, e, q, "mu", u, w))
                for u, w in nu[q].items():
                    if (u // 2 in A and w // 2 in B) or (u // 2 in B and w // 2 in A):
                        total_fails["G1"] += 1
                        if len(fail_examples["G1"]) < 5:
                            fail_examples["G1"].append((graph_name, idx, e, q, "nu", u, w))

            # G1b
            for q in (2 * e, 2 * e + 1):
                for s in A:
                    for u in (2 * s, 2 * s + 1):
                        if mu[q][u] != u ^ 1:
                            total_fails["G1b"] += 1
                            if len(fail_examples["G1b"]) < 5:
                                fail_examples["G1b"].append((graph_name, idx, e, q, "A", u, mu[q][u]))
                for s in B:
                    for u in (2 * s, 2 * s + 1):
                        if nu[q][u] != u ^ 1:
                            total_fails["G1b"] += 1
                            if len(fail_examples["G1b"]) < 5:
                                fail_examples["G1b"].append((graph_name, idx, e, q, "B", u, nu[q][u]))

            # G2
            for b in blocks:
                b_set = set(b)
                if not (b_set & Z):
                    if not (b_set <= A or b_set <= B or (len(b_set) == 1 and list(b_set)[0] in Kc)):
                        total_fails["G2"] += 1
                        if len(fail_examples["G2"]) < 5:
                            fail_examples["G2"].append((graph_name, idx, e, b))

            # G3
            for b in blocks:
                b_set = set(b)
                if len(b_set & (A | Z)) == 1 or len(b_set & (B | Z)) == 1:
                    total_fails["G3"] += 1
                    if len(fail_examples["G3"]) < 5:
                        fail_examples["G3"].append((graph_name, idx, e, b, A, B, Z))

            # P1
            if len(A | Z) == 1 or len(B | Z) == 1:
                total_fails["P1"] += 1
                if len(fail_examples["P1"]) < 5:
                    fail_examples["P1"].append((graph_name, idx, e, A, B, Z))

            # BL2
            singletons = {s for b in blocks if len(b) == 1 for s in b}
            if singletons != Kc:
                total_fails["BL2"] += 1
                if len(fail_examples["BL2"]) < 5:
                    fail_examples["BL2"].append((graph_name, idx, e, singletons, Kc))

            # Tallies per anchor
            z_e = len(Z)
            kappa_e = len(Kc)
            O_e_size = len(A) + kappa_e
            anchor_counter[(z_e, kappa_e, O_e_size % 2)] += 1

            # LawO tally
            is_z_union = all(set(b) <= Z or not (set(b) & Z) for b in blocks)
            if is_z_union:
                sorted_sizes = tuple(sorted((len(b) for b in blocks), reverse=True))
                law_o_counter[(((O_e_size - kappa_e) % 2), kappa_e, z_e, sorted_sizes)] += 1

            # Distribution of block types
            for b in blocks:
                if len(b) > 1:
                    b_set = set(b)
                    parts = []
                    if b_set & A:
                        parts.append("A")
                    if b_set & B:
                        parts.append("B")
                    if b_set & Z:
                        parts.append("Z")
                    b_type = "".join(parts)
                    block_type_dist[(b_type, len(b))] += 1
                    if b_type in ("ABZ", "AZ", "BZ"):
                        abz_counter[(len(b), len(b_set & Z), len(b_set & A) % 2)] += 1

    print(f"=== Graph: {graph_name} ===")
    print(f"  (entry, anchor) pairs: {n_pairs}")
    print(f"  distribution of block types: {dict(sorted(block_type_dist.items()))}")
    print(f"  ABZ/AZ/BZ counter: {dict(sorted(abz_counter.items()))}")
    print(f"  per anchor (z_e, kappa_e, |O_e| % 2): {dict(sorted(anchor_counter.items()))}")
    print(f"  LawO tally: {dict(sorted(law_o_counter.items()))}")


def main():
    if len(sys.argv) < 2:
        print("Usage: screen_ctl.py CACHE [GRAPHS]", file=sys.stderr)
        sys.exit(1)

    cache_path = sys.argv[1]
    with open(cache_path, "rb") as f:
        D = pickle.load(f)

    if len(sys.argv) > 2 and sys.argv[2]:
        graphs_filter = set(sys.argv[2].split(","))
    else:
        graphs_filter = None

    all_graphs = []
    seen = set()
    for e in D:
        g = e["graph"]
        if g not in seen:
            seen.add(g)
            all_graphs.append(g)

    if graphs_filter is not None:
        target_graphs = [g for g in all_graphs if g in graphs_filter]
    else:
        target_graphs = all_graphs

    total_fails = Counter()
    fail_examples = defaultdict(list)

    for g in target_graphs:
        entries = [e for e in D if e["graph"] == g]
        screen_graph(entries, g, total_fails, fail_examples)

    if total_fails:
        print(f"failures: {dict(sorted(total_fails.items()))}")
        for k, exs in sorted(fail_examples.items()):
            print(f"  examples for {k}:")
            for ex in exs:
                print(f"    {ex}")
    else:
        print("failures: none")


if __name__ == "__main__":
    main()
