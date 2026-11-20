#!/usr/bin/env python3
"""K-type witness-table generator and chunk file emitter (Track B, stage 1, version 2).

Parses data tables from Conway/Z2KTypeDefs.lean, verifies group actions and orbits,
and generates Lean witness chunks in Conway/Z2KTypeChunks/.
Standard library only.
"""
import argparse
import ast
import collections
import hashlib
import itertools
import os
import random
import re
import sys


def get_repo_root():
    return os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))


def parse_lean_table(content, def_name):
    pattern = r"def\s+" + re.escape(def_name) + r"\b[^=]*:="
    m = re.search(pattern, content)
    if not m:
        raise ValueError(f"Could not find def {def_name}")
    idx = content.find("[", m.end())
    if idx == -1:
        raise ValueError(f"Could not find opening '[' for def {def_name}")
    depth = 0
    end_idx = -1
    for i in range(idx, len(content)):
        c = content[i]
        if c == "[":
            depth += 1
        elif c == "]":
            depth -= 1
            if depth == 0:
                end_idx = i + 1
                break
    if end_idx == -1:
        raise ValueError(f"Unmatched brackets for def {def_name}")
    raw_lit = content[idx:end_idx]
    raw_py = re.sub(r"\btrue\b", "True", raw_lit)
    raw_py = re.sub(r"\bfalse\b", "False", raw_py)
    return ast.literal_eval(raw_py)


def load_tables(repo_root):
    defs_path = os.path.join(repo_root, "Conway/Z2KTypeDefs.lean")
    with open(defs_path, "r", encoding="utf-8") as f:
        content = f.read()

    tcTab = parse_lean_table(content, "tcTab")
    tmaxR = parse_lean_table(content, "tmaxR")
    repTab = parse_lean_table(content, "repTab")
    prefixesR = parse_lean_table(content, "prefixesR")

    # Assert shapes: 21x21, 21 rows, 29x21, 292x11
    assert len(tcTab) == 21 and all(len(r) == 21 for r in tcTab), "tcTab shape mismatch (expected 21x21)"
    assert all(isinstance(x, int) for r in tcTab for x in r), "tcTab element type mismatch"

    assert len(tmaxR) == 21, "tmaxR shape mismatch (expected 21 rows)"
    assert all(
        isinstance(trip, (tuple, list)) and len(trip) == 3 and all(isinstance(x, int) for x in trip)
        for r in tmaxR for trip in r
    ), "tmaxR element type mismatch"

    assert len(repTab) == 29 and all(len(r) == 21 for r in repTab), "repTab shape mismatch (expected 29x21)"
    assert all(isinstance(x, bool) for r in repTab for x in r), "repTab element type mismatch"

    assert len(prefixesR) == 292 and all(len(r) == 11 for r in prefixesR), "prefixesR shape mismatch (expected 292x11)"
    assert all(isinstance(x, bool) for r in prefixesR for x in r), "prefixesR element type mismatch"

    return tcTab, tmaxR, repTab, prefixesR


def nth(g, d):
    return g[d] if 0 <= d < len(g) else False


def applyT(tcTab, t, g):
    return [nth(g, d) for d in tcTab[t]]


def applyTs(tcTab, ts, g):
    res = list(g)
    for t in ts:
        res = applyT(tcTab, t, res)
    return res


def stepR(tmaxR, rp, b):
    if not b:
        return True
    k = len(rp)
    triples = tmaxR[k] if k < len(tmaxR) else []
    for i, o1, o2 in triples:
        if nth(rp, o1) and nth(rp, o2):
            return False
    return True


def walkG(tmaxR, leaf_fn, n, rp):
    if n == 0:
        return [leaf_fn(rp)]
    res = walkG(tmaxR, leaf_fn, n - 1, [False] + rp)
    if stepR(tmaxR, rp, True):
        res.extend(walkG(tmaxR, leaf_fn, n - 1, [True] + rp))
    return res


def stepOk_fwd(tmaxL, pre, b):
    if not b:
        return True
    k = len(pre)
    triples = tmaxL[k] if k < len(tmaxL) else []
    for i, a, bb in triples:
        if nth(pre, a) and nth(pre, bb):
            return False
    return True


def enumerate_leaves_fwd(tmaxL):
    leaves = []

    def dfs(pre):
        if len(pre) == 21:
            leaves.append(list(pre))
            return
        dfs(pre + [False])
        if stepOk_fwd(tmaxL, pre, True):
            dfs(pre + [True])

    dfs([])
    return leaves


def check_tables_step1(tcTab):
    for t in range(21):
        assert sorted(tcTab[t]) == list(range(21)), f"tcTab row {t} is not a permutation of 0..20"

    rng = random.Random(0)
    test_gs = [[bool(rng.getrandbits(1)) for _ in range(21)] for _ in range(100)]
    for t in range(21):
        for g in test_gs:
            assert applyT(tcTab, t, applyT(tcTab, t, g)) == g, f"Involution failed for t={t}"


def check_leaves_and_chunks(tmaxR, prefixesR):
    # Step 2: Leaves by walkG(reverse, 21, [])
    leaves = walkG(tmaxR, lambda rp: rp[::-1], 21, [])

    # Cross-check against forward DFS translated from tmaxR:
    # rewrite each triple (i, o1, o2) in row c as (i, c-1-o1, c-1-o2)
    tmaxL = []
    for c in range(21):
        row = []
        for i, o1, o2 in tmaxR[c]:
            a = c - 1 - o1
            b = c - 1 - o2
            if a > b:
                a, b = b, a
            row.append((i, a, b))
        tmaxL.append(row)

    leaves_fwd = enumerate_leaves_fwd(tmaxL)
    assert leaves == leaves_fwd, "walkG leaves do not match forward DFS leaves!"
    assert len(leaves) == 15796, f"Expected 15796 leaves, got {len(leaves)}"

    # Check walkG(lambda rp: rp, 11, []) == prefixesR
    prefixes11 = walkG(tmaxR, lambda rp: list(rp), 11, [])
    assert prefixes11 == prefixesR, "walkG(rp, 11, []) does not match prefixesR!"

    # Step 3: Sub-chunks
    sub_leaves = {}
    idx = 0
    for j in range(292):
        fwd11 = prefixesR[j][::-1]
        block = []
        while idx < len(leaves) and leaves[idx][:11] == fwd11:
            block.append(leaves[idx])
            idx += 1
        assert len(block) > 0, f"Sub-chunk {j} has 0 leaves"
        assert len(block) <= 253, f"Sub-chunk {j} exceeds max size 253 (has {len(block)})"
        sub_leaves[j] = block

    assert idx == len(leaves), f"Sub-chunks covered {idx} / {len(leaves)} leaves"

    # Step 4: Groups K (0..21)
    distinct_p6 = []
    for j in range(292):
        p6 = tuple(prefixesR[j][::-1][:6])
        if p6 not in distinct_p6:
            distinct_p6.append(p6)
    assert len(distinct_p6) == 22, f"Expected 22 distinct 6-bit prefixes, got {len(distinct_p6)}"

    groups = {}
    for k in range(22):
        p6 = distinct_p6[k]
        j_list = [j for j in range(292) if tuple(prefixesR[j][::-1][:6]) == p6]
        assert j_list == list(range(j_list[0], j_list[-1] + 1)), (
            f"Group {k} is not a contiguous range of j: {j_list}"
        )
        groups[k] = j_list

    expected_group_sizes = [
        1858, 978, 978, 538, 978, 538, 538, 978, 538, 538, 538,
        978, 538, 538, 538, 538, 978, 538, 538, 538, 538, 538
    ]
    actual_group_sizes = [sum(len(sub_leaves[j]) for j in groups[k]) for k in range(22)]
    assert actual_group_sizes == expected_group_sizes, (
        f"Group sizes mismatch: got {actual_group_sizes}, expected {expected_group_sizes}"
    )

    return leaves, sub_leaves, groups, distinct_p6, actual_group_sizes


def compute_orbits_step5(tcTab, repTab, leaves):
    leaves_set = set(tuple(g) for g in leaves)
    all_seen = {}
    parents = {}
    roots = {}
    orbits = []

    for r in range(29):
        rep = tuple(repTab[r])
        roots[r] = rep
        assert rep not in all_seen, f"Representative {r} already in another orbit!"
        all_seen[rep] = r
        parents[rep] = (None, None)
        orbit_r = [rep]
        q = collections.deque([rep])

        while q:
            h = q.popleft()
            h_list = list(h)
            for t in range(21):
                h_next = tuple(applyT(tcTab, t, h_list))
                if h_next not in all_seen:
                    all_seen[h_next] = r
                    parents[h_next] = (h, t)
                    orbit_r.append(h_next)
                    q.append(h_next)
        orbits.append(orbit_r)

    # Check orbits partition the leaves exactly
    seen_set = set(all_seen.keys())
    assert seen_set == leaves_set, (
        f"Orbit union ({len(seen_set)}) != leaf set ({len(leaves_set)})"
    )
    for i in range(29):
        for j in range(i + 1, 29):
            assert set(orbits[i]).isdisjoint(set(orbits[j])), f"Orbits {i} and {j} overlap!"

    # Extract and verify witnesses
    witnesses = {}
    for g_list in leaves:
        g = tuple(g_list)
        r = all_seen[g]
        cur = g
        ts = []
        while cur != roots[r]:
            prev, t = parents[cur]
            ts.append(t)
            cur = prev
        res = applyTs(tcTab, ts, g_list)
        assert res == repTab[r], f"Witness verification failed for leaf {g}: applyTs returned {res}"
        witnesses[g] = [r] + ts

    return witnesses


def format_chunk_lean_v2(K, distinct_p6, groups, sub_leaves, prefixesR, witnesses):
    KK = f"{K:02d}"
    p6 = distinct_p6[K]
    P6_str = "[" + ", ".join("true" if b else "false" for b in p6) + "]"
    j_list = groups[K]
    j0 = f"{j_list[0]:03d}"
    j1 = f"{j_list[-1]:03d}"
    N_total = sum(len(sub_leaves[j]) for j in j_list)

    pairs = []
    for j in j_list:
        JJJ = f"{j:03d}"
        RP_str = "[" + ", ".join("true" if b else "false" for b in prefixesR[j]) + "]"
        block = sub_leaves[j]
        entries = [witnesses[tuple(g)] for g in block]
        entries_lines = ",\n   ".join("[" + ", ".join(map(str, e)) + "]" for e in entries)

        pair = f"""def tabS{JJJ} : List (List Nat) :=
  [{entries_lines}]

/-- The leaves below sub-prefix {JJJ} match tabS{JJJ} entry by entry. -/
theorem chunkS{JJJ} : allW (walkG List.reverse 10 {RP_str}) tabS{JJJ} = true := by
  decide +kernel"""
        pairs.append(pair)

    body = "\n\n".join(pairs)
    axioms_lines = "\n".join(f"#print axioms Matrix99.Z2Block.KType.chunkS{j:03d}" for j in j_list)

    text = f"""/-
K-type witness tables, group {KK} (6-bit prefix {P6_str} written forward, sub-chunks {j0}..{j1},
{N_total} leaves in all).
Generated by scripts/z2_ktype/gen_witness_table.py from the tables of Conway/Z2KTypeDefs.lean.
Entry `r :: ts` of leaf g (walk order): `applyTs ts g = repTab[r]`.  Do not edit by hand.
-/
import Conway.Z2KTypeDefs

namespace Matrix99
namespace Z2Block
namespace KType

{body}

end KType
end Z2Block
end Matrix99

{axioms_lines}
"""
    return text


def run_selftest(tmaxR, dfs_leaves, part=None):
    # Triple test using tmaxR rewritten to forward coordinates
    bad_pairs = []
    for c in range(21):
        c_bad = []
        for i, o1, o2 in tmaxR[c]:
            a = c - 1 - o1
            b = c - 1 - o2
            c_bad.append((a, b))
        bad_pairs.append(c_bad)

    def passes_triple_test(g):
        for c in range(21):
            if g[c]:
                for a, b in bad_pairs[c]:
                    if g[a] and g[b]:
                        return False
        return True

    if part is not None:
        bit0 = bool((part >> 1) & 1)
        bit1 = bool(part & 1)
        print(f"Running selftest part {part}: leading bits [bit0={bit0}, bit1={bit1}]")
        expected = [g for g in dfs_leaves if g[0] == bit0 and g[1] == bit1]
        pool = itertools.product([bit0], [bit1], *([[False, True]] * 19))
    else:
        print("Running full selftest over 2^21 bit vectors...")
        expected = dfs_leaves
        pool = itertools.product([False, True], repeat=21)

    kept = []
    total = 0
    for vec in pool:
        total += 1
        if passes_triple_test(vec):
            kept.append(list(vec))

    kept.sort()

    print(f"Brute force tested: {total} vectors")
    print(f"Kept valid vectors: {len(kept)}")
    print(f"Expected DFS leaves: {len(expected)}")
    assert len(kept) == len(expected), f"Count mismatch: kept {len(kept)} vs expected {len(expected)}"
    assert kept == expected, "Order or content mismatch between brute-force and DFS leaves!"
    print("Brute force matches DFS leaf list exactly.")
    print("ALL ASSERTIONS PASSED")


def main():
    parser = argparse.ArgumentParser(description="K-type witness-table generator v2.")
    parser.add_argument("--chunk", type=int, default=None, help="Generate group K (0..21)")
    parser.add_argument("--all", action="store_true", help="Generate all 22 groups")
    parser.add_argument("--selftest", action="store_true", help="Run full brute-force selftest")
    parser.add_argument("--selftest-part", type=int, default=None, help="Run selftest part J (0..3)")
    args = parser.parse_args()

    repo_root = get_repo_root()
    tcTab, tmaxR, repTab, prefixesR = load_tables(repo_root)

    # Step 1: verify table properties
    check_tables_step1(tcTab)

    # Step 2-4: enumerate leaves, sub-chunks, groups
    leaves, sub_leaves, groups, distinct_p6, group_sizes = check_leaves_and_chunks(tmaxR, prefixesR)

    if args.selftest or args.selftest_part is not None:
        part = args.selftest_part if args.selftest_part is not None else None
        run_selftest(tmaxR, leaves, part=part)
        return 0

    if args.chunk is None and not args.all:
        print("Please specify --chunk K, --all, --selftest, or --selftest-part J", file=sys.stderr)
        return 1

    # Step 5: BFS orbits and witness extraction
    witnesses = compute_orbits_step5(tcTab, repTab, leaves)

    groups_to_generate = list(range(22)) if args.all else [args.chunk]
    chunks_dir = os.path.join(repo_root, "Conway/Z2KTypeChunks")
    os.makedirs(chunks_dir, exist_ok=True)

    written_files = []
    print(f"Total leaves: {len(leaves)}")
    print(f"Group sizes ({len(group_sizes)} groups): {group_sizes}")

    for k in groups_to_generate:
        j_list = groups[k]
        j0 = f"{j_list[0]:03d}"
        j1 = f"{j_list[-1]:03d}"
        per_j_sizes = {f"{j:03d}": len(sub_leaves[j]) for j in j_list}

        all_group_leaves = [g for j in j_list for g in sub_leaves[j]]
        entries = [witnesses[tuple(g)] for g in all_group_leaves]
        lens = [len(e) - 1 for e in entries]  # len(ts)

        max_len = max(lens)
        hist_len = dict(sorted(collections.Counter(lens).items()))

        print(f"\n--- Group {k:02d} ---")
        print(f"j range: {j0}..{j1} ({len(j_list)} sub-chunks)")
        print(f"Per-j block sizes: {per_j_sizes}")
        print(f"Total entries: {len(entries)}")
        print(f"Max len(ts): {max_len}")
        print(f"len(ts) histogram: {hist_len}")

        lean_code = format_chunk_lean_v2(k, distinct_p6, groups, sub_leaves, prefixesR, witnesses)
        out_path = os.path.join(chunks_dir, f"C{k:02d}.lean")
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(lean_code)

        sz = os.path.getsize(out_path)
        sha = hashlib.sha256(lean_code.encode("utf-8")).hexdigest()
        written_files.append((out_path, sz, sha))
        print(f"Wrote {out_path} (size: {sz} bytes, sha256: {sha})")

    print("\nSummary of written files:")
    for path, sz, sha in written_files:
        print(f"  {path}: {sz} bytes, sha256={sha}")

    print("ALL ASSERTIONS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
