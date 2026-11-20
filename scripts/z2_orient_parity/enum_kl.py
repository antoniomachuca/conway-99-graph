"""Global (K, L) enumeration for note 29 (Part 2 of SPEC_H1).
"""
import itertools
import os
import random
import sys
from collections import Counter, defaultdict

PAIRS = [(i, j) for i in range(7) for j in range(i + 1, 7)]
PAIR_MAP = {p: idx for idx, p in enumerate(PAIRS)}

# Precompute permutations and action on PAIRS
PERMS = list(itertools.permutations(range(7)))
PERM_PAIR_MAP = [
    [PAIR_MAP[(min(g[u], g[v]), max(g[u], g[v]))] for u, v in PAIRS]
    for g in PERMS
]

# Precompute vertex incident pair masks and subset edge masks for Hakimi
INCIDENT_MASKS = [0] * 7
for idx, (u, v) in enumerate(PAIRS):
    INCIDENT_MASKS[u] |= 1 << idx
    INCIDENT_MASKS[v] |= 1 << idx

SUBSET_DATA = []
for r in range(1, 8):
    for S in itertools.combinations(range(7), r):
        s_mask = sum(1 << v for v in S)
        e_mask = 0
        for idx, (u, v) in enumerate(PAIRS):
            if u in S and v in S:
                e_mask |= 1 << idx
        SUBSET_DATA.append((s_mask, e_mask))


def get_type_and_deg(mask):
    adj = [[] for _ in range(7)]
    deg = [0] * 7
    for idx, (u, v) in enumerate(PAIRS):
        if (mask >> idx) & 1:
            adj[u].append(v)
            adj[v].append(u)
            deg[u] += 1
            deg[v] += 1
    if any(d > 2 for d in deg):
        return None, None
    visited = [False] * 7
    comps = []
    for i in range(7):
        if not visited[i]:
            nodes = []
            q = [i]
            visited[i] = True
            edges_count = 0
            while q:
                u = q.pop(0)
                nodes.append(u)
                edges_count += len(adj[u])
                for v in adj[u]:
                    if not visited[v]:
                        visited[v] = True
                        q.append(v)
            n = len(nodes)
            m = edges_count // 2
            if m == n:
                comps.append(("C", n))
            elif m == n - 1:
                comps.append(("P", n))
            else:
                assert False
    comps.sort()
    return tuple(comps), deg


def compute_k_types(force_recompute=False):
    """Enumerate all 21-bit masks with max deg <= 2, group into types, return sorted types list."""
    cache_path = os.path.join(os.path.dirname(__file__), "out", "k_types.pkl")
    if not force_recompute and os.path.exists(cache_path):
        import pickle
        with open(cache_path, "rb") as f:
            return pickle.load(f)

    types_dict = {}
    labelled_counts = Counter()
    total_valid = 0
    for m in range(1 << 21):
        t, _ = get_type_and_deg(m)
        if t is not None:
            total_valid += 1
            labelled_counts[t] += 1
            if t not in types_dict or m < types_dict[t]:
                types_dict[t] = m

    types_list = []
    for t, rep_m in types_dict.items():
        k_edges = bin(rep_m).count("1")
        types_list.append((k_edges, rep_m, t, labelled_counts[t]))
    types_list.sort(key=lambda item: (item[0], item[1]))

    # Compute Stab_r for each type
    res = []
    for r, (k_edges, rep_m, t, lab_cnt) in enumerate(types_list):
        stab = []
        for g_idx, ppm in enumerate(PERM_PAIR_MAP):
            gm = 0
            for bit in range(21):
                if (rep_m >> bit) & 1:
                    gm |= 1 << ppm[bit]
            if gm == rep_m:
                stab.append(g_idx)
        res.append({
            "r": r,
            "k_edges": k_edges,
            "rep_mask": rep_m,
            "type_tuple": t,
            "lab_count": lab_cnt,
            "stab_indices": stab,
        })
    os.makedirs(os.path.dirname(cache_path), exist_ok=True)
    import pickle
    with open(cache_path, "wb") as f:
        pickle.dump((total_valid, res), f)
    return total_valid, res


def build_chunk_tables(stab_indices):
    tables = []
    for g_idx in stab_indices:
        ppm = PERM_PAIR_MAP[g_idx]
        t0 = [0] * 128
        t1 = [0] * 128
        t2 = [0] * 128
        for c in range(128):
            out0 = 0
            out1 = 0
            out2 = 0
            for bit in range(7):
                if (c >> bit) & 1:
                    out0 |= 1 << ppm[bit]
                    out1 |= 1 << ppm[bit + 7]
                    out2 |= 1 << ppm[bit + 14]
            t0[c] = out0
            t1[c] = out1
            t2[c] = out2
        tables.append((t0, t1, t2))
    return tables


def sweep_orbits(rep_mask, stab_indices):
    k_edges = bin(rep_mask).count("1")
    c_bits = [bit for bit in range(21) if not ((rep_mask >> bit) & 1)]
    assert len(c_bits) == 21 - k_edges

    chunk_tables = build_chunk_tables(stab_indices)
    visited = bytearray(1 << 21)
    orbits = []
    num_subsets = 1 << len(c_bits)

    for m in range(num_subsets):
        # Construct L_mask in increasing order
        l_mask = 0
        for j, b in enumerate(c_bits):
            if (m >> j) & 1:
                l_mask |= 1 << b

        if not visited[l_mask]:
            c0 = l_mask & 127
            c1 = (l_mask >> 7) & 127
            c2 = (l_mask >> 14) & 127
            sz = 0
            for t0, t1, t2 in chunk_tables:
                gm = t0[c0] | t1[c1] | t2[c2]
                if not visited[gm]:
                    visited[gm] = 1
                    sz += 1
            orbits.append((l_mask, sz))
    return orbits


def check_phase1(k_mask, l_mask, orient_dict):
    """Re-check phase 1 witness."""
    deg_K = [0] * 7
    deg_L = [0] * 7
    deg_Z = [0] * 7
    a = [0] * 7
    b = [0] * 7
    for idx, (u, v) in enumerate(PAIRS):
        if (k_mask >> idx) & 1:
            deg_K[u] += 1
            deg_K[v] += 1
        elif (l_mask >> idx) & 1:
            deg_L[u] += 1
            deg_L[v] += 1
            d = orient_dict[idx]
            if d == 1:
                a[u] += 1
                b[v] += 1
            else:
                a[v] += 1
                b[u] += 1
        else:
            deg_Z[u] += 1
            deg_Z[v] += 1

    for e in range(7):
        ke, ze, de = deg_K[e], deg_Z[e], deg_L[e]
        ae, be = a[e], b[e]
        if ze == 0:
            if ke == 0 and ae not in (0, 2, 4, 6):
                return False
            if ke == 1 and ae not in (0, 5):
                return False
            if ke == 2 and ae not in (0, 4):
                return False
        elif ze == 1:
            if not (ae >= 1 and be >= 1):
                return False
    return True


def solve_phase1_and_2r(k_mask, l_mask):
    """Returns (p1_pass, p2r_pass, witness_orient, disagree)."""
    deg_K = [0] * 7
    deg_L = [0] * 7
    deg_Z = [0] * 7
    L_pairs = []
    c_mask = ((1 << 21) - 1) ^ k_mask
    z_mask = c_mask ^ l_mask

    for idx, (u, v) in enumerate(PAIRS):
        if (k_mask >> idx) & 1:
            deg_K[u] += 1
            deg_K[v] += 1
        elif (l_mask >> idx) & 1:
            deg_L[u] += 1
            deg_L[v] += 1
            L_pairs.append((idx, u, v))
        else:
            deg_Z[u] += 1
            deg_Z[v] += 1

    allowed = []
    for e in range(7):
        ke, ze, de = deg_K[e], deg_Z[e], deg_L[e]
        if ze == 0:
            if ke == 0:
                vals = {0, 2, 4, 6}
            elif ke == 1:
                vals = {0, 5}
            elif ke == 2:
                vals = {0, 4}
            else:
                vals = set()
        elif ze == 1:
            vals = set(range(1, de))
        else:
            vals = set(range(0, de + 1))
        vals = {x for x in vals if 0 <= x <= de}
        allowed.append(vals)

    # Sort L_pairs to complete vertices early
    # Greedy: sort by sum of vertex degrees or vertex indices
    L_pairs.sort(key=lambda item: (min(item[1], item[2]), max(item[1], item[2])))

    m = len(L_pairs)
    rem_d = list(deg_L)
    cur_a = [0] * 7
    cur_orient = [0] * m

    witness_p1 = None
    witness_p2r = None

    def satisfies_c2(orient):
        A = [set() for _ in range(7)]
        B = [set() for _ in range(7)]
        for (idx, u, v), d in zip(L_pairs, orient):
            if d == 1:
                A[u].add(v)
                B[v].add(u)
            else:
                A[v].add(u)
                B[u].add(v)
        M = {}
        for e in range(7):
            if deg_Z[e] == 0 and deg_K[e] == 0:
                ae = len(A[e])
                if ae == 2:
                    M[e] = A[e]
                elif ae == 4:
                    M[e] = B[e]
        for e, Me in M.items():
            for s, Ms in M.items():
                if e != s and s in Me and e in Ms:
                    if (Me - {s}) == (Ms - {e}):
                        return False
        return True

    def dfs(idx):
        nonlocal witness_p1, witness_p2r
        if idx == m:
            if witness_p1 is None:
                witness_p1 = list(cur_orient)
            if satisfies_c2(cur_orient):
                witness_p2r = list(cur_orient)
                return True
            return False

        _, u, v = L_pairs[idx]
        rem_d[u] -= 1
        rem_d[v] -= 1

        # Try u -> v
        cur_a[u] += 1
        if any(cur_a[u] <= x <= cur_a[u] + rem_d[u] for x in allowed[u]) and \
           any(cur_a[v] <= x <= cur_a[v] + rem_d[v] for x in allowed[v]):
            cur_orient[idx] = 1
            if dfs(idx + 1):
                return True
        cur_a[u] -= 1

        # Try v -> u
        cur_a[v] += 1
        if any(cur_a[u] <= x <= cur_a[u] + rem_d[u] for x in allowed[u]) and \
           any(cur_a[v] <= x <= cur_a[v] + rem_d[v] for x in allowed[v]):
            cur_orient[idx] = -1
            if dfs(idx + 1):
                return True
        cur_a[v] -= 1

        rem_d[u] += 1
        rem_d[v] += 1
        return False

    if not any(len(a) == 0 for a in allowed):
        dfs(0)

    p1_pass = 1 if witness_p1 is not None else 0
    p2r_pass = 1 if witness_p2r is not None else 0
    disagree = False

    orient_dict = {}
    if witness_p1 is not None:
        for (idx, u, v), d in zip(L_pairs, witness_p1):
            orient_dict[idx] = d
        assert check_phase1(k_mask, l_mask, orient_dict)
    else:
        # Method (b) Hakimi check for disagreement
        len_L = len(L_pairs)
        # Enumerate candidate out-degree vectors with sum len_L
        hakimi_passed = False
        for cand in itertools.product(*allowed):
            if sum(cand) == len_L:
                # Check Hakimi
                ok = True
                for s_mask, e_mask in SUBSET_DATA:
                    s_sum = sum(cand[v] for v in range(7) if (s_mask >> v) & 1)
                    e_cnt = bin(l_mask & e_mask).count("1")
                    if s_sum < e_cnt:
                        ok = False
                        break
                if ok:
                    hakimi_passed = True
                    break
        if hakimi_passed:
            disagree = True

    return p1_pass, p2r_pass, (witness_p1, L_pairs), disagree


def solve_phase2g(k_mask, l_mask):
    """Generate phase-1 orientations with DFS, search for valid selection of admissible partitions."""
    deg_K = [0] * 7
    deg_L = [0] * 7
    deg_Z = [0] * 7
    L_pairs = []
    K_set = set()
    c_mask = ((1 << 21) - 1) ^ k_mask
    z_mask = c_mask ^ l_mask

    for idx, (u, v) in enumerate(PAIRS):
        if (k_mask >> idx) & 1:
            deg_K[u] += 1
            deg_K[v] += 1
            K_set.add((min(u, v), max(u, v)))
        elif (l_mask >> idx) & 1:
            deg_L[u] += 1
            deg_L[v] += 1
            L_pairs.append((idx, u, v))
        else:
            deg_Z[u] += 1
            deg_Z[v] += 1

    allowed = []
    for e in range(7):
        ke, ze, de = deg_K[e], deg_Z[e], deg_L[e]
        if ze == 0:
            if ke == 0:
                vals = {0, 2, 4, 6}
            elif ke == 1:
                vals = {0, 5}
            elif ke == 2:
                vals = {0, 4}
            else:
                vals = set()
        elif ze == 1:
            vals = set(range(1, de))
        else:
            vals = set(range(0, de + 1))
        vals = {x for x in vals if 0 <= x <= de}
        allowed.append(vals)

    if any(len(a) == 0 for a in allowed):
        return 0

    m = len(L_pairs)
    rem_d = list(deg_L)
    cur_a = [0] * 7
    cur_orient = [0] * m

    def check_selection(admissible_per_v):
        """Backtracking search for valid selection (pi_0..pi_6)."""
        sel = [None] * 7

        def search_sel(e):
            if e == 7:
                return True
            for pi_e in admissible_per_v[e]:
                # Check compatibility of pi_e with already selected sel[0..e-1]
                # Conditions C1 and C2 for any 2-block
                valid = True
                two_blocks_e = [b for b in pi_e if len(b) == 2]
                for b in two_blocks_e:
                    s1, s2 = tuple(b)
                    # Check against s1 if s1 < e
                    if s1 < e:
                        pi_s1 = sel[s1]
                        # C1: if {e, s1} in Z, e in no 2-block of pi_s1
                        if (z_mask >> PAIR_MAP[(min(e, s1), max(e, s1))]) & 1:
                            if any(e in b2 for b2 in pi_s1 if len(b2) == 2):
                                valid = False
                                break
                        # C2: {e, s2} is not a block of pi_s1
                        if frozenset([e, s2]) in pi_s1:
                            valid = False
                            break
                    # Check against s2 if s2 < e
                    if s2 < e:
                        pi_s2 = sel[s2]
                        # C1: if {e, s2} in Z, e in no 2-block of pi_s2
                        if (z_mask >> PAIR_MAP[(min(e, s2), max(e, s2))]) & 1:
                            if any(e in b2 for b2 in pi_s2 if len(b2) == 2):
                                valid = False
                                break
                        # C2: {e, s1} is not a block of pi_s2
                        if frozenset([e, s1]) in pi_s2:
                            valid = False
                            break

                # Also check any 2-block in sel[prev] where e is one of the vertices
                if valid:
                    for prev in range(e):
                        for b_prev in sel[prev]:
                            if len(b_prev) == 2 and e in b_prev:
                                other_v = next(iter(b_prev - {e}))
                                # prev has 2-block {e, other_v}
                                # C1: if {prev, e} in Z, prev in no 2-block of pi_e
                                if (z_mask >> PAIR_MAP[(min(prev, e), max(prev, e))]) & 1:
                                    if any(prev in b2 for b2 in two_blocks_e):
                                        valid = False
                                        break
                                # C2: {prev, other_v} is not a block of pi_e
                                if frozenset([prev, other_v]) in pi_e:
                                    valid = False
                                    break
                        if not valid:
                            break

                if valid:
                    sel[e] = pi_e
                    if search_sel(e + 1):
                        return True
                    sel[e] = None
            return False

        return search_sel(0)

    def test_orientation(orient):
        A = [set() for _ in range(7)]
        B = [set() for _ in range(7)]
        Z = [set() for _ in range(7)]
        for idx, (u, v) in enumerate(PAIRS):
            if (z_mask >> idx) & 1:
                Z[u].add(v)
                Z[v].add(u)
        for (idx, u, v), d in zip(L_pairs, orient):
            if d == 1:
                A[u].add(v)
                B[v].add(u)
            else:
                A[v].add(u)
                B[u].add(v)

        admissible_per_v = []
        for e in range(7):
            ke = deg_K[e]
            other = [s for s in range(7) if s != e]
            singletons = {s for s in other if (min(e, s), max(e, s)) in K_set}
            rem = [s for s in other if s not in singletons]

            cand_partitions = []
            if ke == 1:
                cand_partitions.append([tuple(sorted(rem))])
            elif ke == 2:
                cand_partitions.append([tuple(sorted(rem))])
            elif ke == 0:
                # (6,)
                cand_partitions.append([tuple(sorted(rem))])
                # (4, 2)
                for pair in itertools.combinations(rem, 2):
                    rest = tuple(sorted(s for s in rem if s not in pair))
                    cand_partitions.append([pair, rest])
                # (2, 2, 2)
                def pair_partitions(items):
                    if not items:
                        yield []
                        return
                    first = items[0]
                    for i in range(1, len(items)):
                        p = (first, items[i])
                        rest = [x for j, x in enumerate(items) if j != 0 and j != i]
                        for sub in pair_partitions(rest):
                            yield [p] + sub
                for pp in pair_partitions(rem):
                    cand_partitions.append(pp)
            else:
                return False  # ke >= 3, no admissible partition

            admissible = []
            Ae, Be, Ze = A[e], B[e], Z[e]
            for non_singletons in cand_partitions:
                ok = True
                for b in non_singletons:
                    b_set = set(b)
                    ab = len(b_set & Ae)
                    bb = len(b_set & Be)
                    zb = len(b_set & Ze)
                    if zb == 0 and (ab > 0 and bb > 0):
                        ok = False
                        break
                    if ab + zb == 1 or bb + zb == 1:
                        ok = False
                        break
                if ok:
                    full_blocks = {frozenset([s]) for s in singletons} | {frozenset(b) for b in non_singletons}
                    admissible.append(full_blocks)

            if not admissible:
                return False
            admissible_per_v.append(admissible)

        return check_selection(admissible_per_v)

    # Search for an orientation passing phase 1 that has a valid selection
    found_2g = False

    def dfs(idx):
        nonlocal found_2g
        if idx == m:
            if test_orientation(cur_orient):
                found_2g = True
                return True
            return False

        _, u, v = L_pairs[idx]
        rem_d[u] -= 1
        rem_d[v] -= 1

        # Option 1: u -> v
        cur_a[u] += 1
        if any(cur_a[u] <= x <= cur_a[u] + rem_d[u] for x in allowed[u]) and \
           any(cur_a[v] <= x <= cur_a[v] + rem_d[v] for x in allowed[v]):
            cur_orient[idx] = 1
            if dfs(idx + 1):
                return True
        cur_a[u] -= 1

        # Option 2: v -> u
        cur_a[v] += 1
        if any(cur_a[u] <= x <= cur_a[u] + rem_d[u] for x in allowed[u]) and \
           any(cur_a[v] <= x <= cur_a[v] + rem_d[v] for x in allowed[v]):
            cur_orient[idx] = -1
            if dfs(idx + 1):
                return True
        cur_a[v] -= 1

        rem_d[u] += 1
        rem_d[v] += 1
        return False

    dfs(0)
    return 1 if found_2g else 0


def cmd_types():
    total_valid, types_list = compute_k_types(force_recompute=True)
    print(f"Count including empty graph: {total_valid}")
    print(f"Count excluding empty graph: {total_valid - 1}")
    print(f"Number of types: {len(types_list)}")
    for item in types_list:
        r = item["r"]
        t = item["type_tuple"]
        k = item["k_edges"]
        rep_m = item["rep_mask"]
        stab_sz = len(item["stab_indices"])
        lab = item["lab_count"]
        k_edges = [PAIRS[bit] for bit in range(21) if (rep_m >> bit) & 1]
        print(f"r={r:2d} |K|={k} rep_mask={rep_m:7d} |Stab|={stab_sz:4d} labelled={lab:5d} type={t} K_edges={k_edges}")


def format_failing_line(k_mask, l_mask, failed_phase):
    c_mask = ((1 << 21) - 1) ^ k_mask
    z_mask = c_mask ^ l_mask
    K_edges = [PAIRS[i] for i in range(21) if (k_mask >> i) & 1]
    L_edges = [PAIRS[i] for i in range(21) if (l_mask >> i) & 1]
    Z_edges = [PAIRS[i] for i in range(21) if (z_mask >> i) & 1]
    zk = []
    for e in range(7):
        ze = sum(1 for i in range(21) if ((z_mask >> i) & 1) and (PAIRS[i][0] == e or PAIRS[i][1] == e))
        ke = sum(1 for i in range(21) if ((k_mask >> i) & 1) and (PAIRS[i][0] == e or PAIRS[i][1] == e))
        zk.append((ze, ke))
    return f"K={K_edges} L={L_edges} Z={Z_edges} (z,kappa)={zk} failed={failed_phase}"


def cmd_run(R, start=0, count=None):
    total_valid, types_list = compute_k_types()
    if R < 0 or R >= len(types_list):
        print(f"Error: type {R} out of range (0..{len(types_list)-1})", file=sys.stderr)
        sys.exit(1)

    type_info = types_list[R]
    rep_mask = type_info["rep_mask"]
    stab_indices = type_info["stab_indices"]
    orbits = sweep_orbits(rep_mask, stab_indices)

    num_orbits = len(orbits)
    sum_sizes = sum(sz for _, sz in orbits)
    print(f"Type r={R}: swept {num_orbits} orbits, sum of orbit sizes = {sum_sizes}")

    if start < 0 or start >= num_orbits:
        print(f"Start index {start} out of range (0..{num_orbits-1})", file=sys.stderr)
        sys.exit(1)

    if count is None:
        end = num_orbits
    else:
        end = min(start + count, num_orbits)

    # 2G sample of 200 per K-type
    rng = random.Random(29)
    sample_size = min(200, num_orbits)
    sample_indices = set(rng.sample(range(num_orbits), sample_size))

    out_dir = os.path.join(os.path.dirname(__file__), "out")
    os.makedirs(out_dir, exist_ok=True)
    out_tsv = os.path.join(out_dir, f"r{R}_{start}.tsv")

    num_tested = 0
    num_fail_p1 = 0
    num_fail_p2r = 0
    num_disagree = 0
    failing_list = []

    # Sanity check for r=0: whether L = all 21 pairs fails phase 1
    if R == 0:
        all_21_mask = (1 << 21) - 1
        p1_all, _, _, _ = solve_phase1_and_2r(rep_mask, all_21_mask)
        print(f"Sanity check r=0: L = all 21 pairs phase 1 passes: {p1_all == 1} (expected: False)")

    with open(out_tsv, "w") as f:
        for idx in range(start, end):
            l_mask, orb_sz = orbits[idx]
            len_L = bin(l_mask).count("1")
            len_Z = 21 - type_info["k_edges"] - len_L

            p1, p2r, witness, disagree_hakimi = solve_phase1_and_2r(rep_mask, l_mask)

            if disagree_hakimi:
                num_disagree += 1

            # Decide whether to run 2G:
            # Run 2G on: (i) p1 == 1 and p2r == 0, (ii) idx in sample_indices and p2r == 1
            run_2g = False
            if p1 == 1 and p2r == 0:
                run_2g = True
            elif idx in sample_indices and p2r == 1:
                run_2g = True

            p2g_str = "-"
            if run_2g:
                p2g = solve_phase2g(rep_mask, l_mask)
                p2g_str = str(p2g)
                if p2g != p2r:
                    num_disagree += 1
                    print(f"DISAGREE at r={R} idx={idx}: p2r={p2r} vs p2g={p2g}")

            f.write(f"{l_mask}\t{orb_sz}\t{len_L}\t{len_Z}\t{p1}\t{p2r}\t{p2g_str}\n")
            num_tested += 1

            if p1 == 0:
                num_fail_p1 += 1
                failing_list.append(format_failing_line(rep_mask, l_mask, "phase1"))
            elif p2r == 0:
                num_fail_p2r += 1
                failing_list.append(format_failing_line(rep_mask, l_mask, "phase2R"))

    print(f"Tested: {num_tested}")
    print(f"Failing phase 1: {num_fail_p1}")
    print(f"Passing phase 1 but failing 2R: {num_fail_p2r}")
    print(f"DISAGREE lines: {num_disagree}")
    print(f"Failing representatives count: {len(failing_list)}")
    if failing_list:
        print("Failing representatives:")
        for line in failing_list:
            print(f"  {line}")


def cmd_summary():
    """Aggregate all r{R}_*.tsv files and write summary.tsv and failing.txt."""
    total_valid, types_list = compute_k_types()
    out_dir = os.path.join(os.path.dirname(__file__), "out")
    summary_tsv = os.path.join(out_dir, "summary.tsv")
    failing_txt = os.path.join(out_dir, "failing.txt")

    total_classes = 0
    total_fail_p1 = 0
    total_fail_p2r = 0
    total_passing_both = 0
    total_disagree = 0
    all_failing = []

    with open(summary_tsv, "w") as sf:
        sf.write("r\ttype\t|K_r|\t|Stab_r|\tL_classes\tfail_phase1\tfail_2R\tpass_both\tdisagree\n")
        for item in types_list:
            r = item["r"]
            t = item["type_tuple"]
            k = item["k_edges"]
            stab_sz = len(item["stab_indices"])
            rep_mask = item["rep_mask"]

            # Read all tsv files matching r{r}_*.tsv
            tsv_files = [fn for fn in os.listdir(out_dir) if fn.startswith(f"r{r}_") and fn.endswith(".tsv")]
            if not tsv_files:
                print(f"Warning: no TSV files found for r={r}", file=sys.stderr)
                continue

            # Read entries
            n_classes = 0
            n_fail_p1 = 0
            n_fail_p2r = 0
            n_pass_both = 0
            n_disagree = 0

            # Sort files by start index
            tsv_files.sort(key=lambda fn: int(fn.split("_")[1].split(".")[0]))
            for fn in tsv_files:
                with open(os.path.join(out_dir, fn)) as f:
                    for line in f:
                        line = line.strip()
                        if not line:
                            continue
                        parts = line.split("\t")
                        l_mask = int(parts[0])
                        p1 = int(parts[4])
                        p2r = int(parts[5])
                        p2g_str = parts[6]

                        n_classes += 1
                        if p1 == 0:
                            n_fail_p1 += 1
                            all_failing.append(format_failing_line(rep_mask, l_mask, "phase1"))
                        elif p2r == 0:
                            n_fail_p2r += 1
                            all_failing.append(format_failing_line(rep_mask, l_mask, "phase2R"))
                        else:
                            n_pass_both += 1

                        if p2g_str != "-":
                            p2g = int(p2g_str)
                            if p2g != p2r:
                                n_disagree += 1

            total_classes += n_classes
            total_fail_p1 += n_fail_p1
            total_fail_p2r += n_fail_p2r
            total_passing_both += n_pass_both
            total_disagree += n_disagree

            sf.write(f"{r}\t{t}\t{k}\t{stab_sz}\t{n_classes}\t{n_fail_p1}\t{n_fail_p2r}\t{n_pass_both}\t{n_disagree}\n")

        sf.write(f"TOTAL\tall\t-\t-\t{total_classes}\t{total_fail_p1}\t{total_fail_p2r}\t{total_passing_both}\t{total_disagree}\n")

    with open(failing_txt, "w") as ff:
        for fl in all_failing:
            ff.write(fl + "\n")

    print(f"Summary written to {summary_tsv}")
    print(f"Failing list ({len(all_failing)} lines) written to {failing_txt}")


def main():
    if len(sys.argv) < 2:
        print("Usage: enum_kl.py types | run R [START COUNT] | summary", file=sys.stderr)
        sys.exit(1)

    cmd = sys.argv[1]
    if cmd == "types":
        cmd_types()
    elif cmd == "run":
        if len(sys.argv) < 3:
            print("Usage: enum_kl.py run R [START COUNT]", file=sys.stderr)
            sys.exit(1)
        R = int(sys.argv[2])
        start = int(sys.argv[3]) if len(sys.argv) > 3 else 0
        count = int(sys.argv[4]) if len(sys.argv) > 4 else None
        cmd_run(R, start, count)
    elif cmd == "summary":
        cmd_summary()
    else:
        print(f"Unknown command: {cmd}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
