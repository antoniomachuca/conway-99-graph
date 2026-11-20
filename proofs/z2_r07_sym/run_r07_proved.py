#!/usr/bin/env python3
"""Full certified DRAT CubeTree campaign for r07 bk0 on omarchy (12 parallel workers).

Strict binary CubeTree (T.wf = true) rooted at:
  F0 = Z2K_base + cut_tail_v2 + Z2K2_r07_units + bk0_pos6 ([46, 74, 129, 157, 3769, 3854]).
Sequential S1-comb + 2-var binary splits on R_6 orbits:
  d=0: x0 = 10 (lo(0,6)), folding {(1,0),(2,3),(3,2)} -> canonical (0,1) via Stab(bk0, x0).
  d=1: x1 = 28 (lo(2,6)) under (0,1).
  d=2: x2 = 20 (lo(1,6)) under any surviving d=1 leaf.
  d=3 (fallback if any d=2 leaf exceeds solver caps): x3 = 34 (lo(3,6)).
Every non-folded leaf is solved with binary DRAT and verified with drat-trim (s VERIFIED, rc=0).
"""
import concurrent.futures
import hashlib
import json
import os
import subprocess
import sys
import time

WORK_DIR = "/home/antoniomachuca/conway_kit/r07_proved_20261120"
CAD2 = "/home/antoniomachuca/conway_kit/tools/cadical2/build/cadical"
KISS = "/home/antoniomachuca/conway_kit/tools/kissat/build/kissat"
DRAT = "/home/antoniomachuca/conway_kit/tools/drat-trim/drat-trim"
WORKERS = 12

# Geometry tables for m=7 (exact match to Conway/Z2Quotient.lean & Conway/Z84Subconstituent.lean)
REP = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
       44, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81]
NE_PAIRS = [(a, b) for a in range(14) for b in range(a + 1, 14) if a // 2 != b // 2]
PIDX = {p: i for i, p in enumerate(NE_PAIRS)}
TWIN14 = lambda a: 2 * (a // 2) + (1 - a % 2)
FLIP = [PIDX[tuple(sorted((TWIN14(u), TWIN14(w))))] for (u, w) in NE_PAIRS]

def xvar(u, w):
    return 1 + 84 * min(u, w) + max(u, w)

def s1_group(o_row, o_lo, o_hi):
    u = REP[o_row]
    return [xvar(u, REP[o_lo]), xvar(u, FLIP[REP[o_lo]]),
            xvar(u, REP[o_hi]), xvar(u, FLIP[REP[o_hi]])]

def pair_vars(oa, ob):
    u = REP[oa]
    return [xvar(u, REP[ob]), xvar(u, FLIP[REP[ob]])]

def build_comb_tree(vs, child_fn):
    """Sequential comb tree over vs = [v0, v1, v2, v3]:
       node v0 (child_fn(0, [+v0]), node v1 (child_fn(1, [-v0,+v1]), ... leaf_neg))"""
    def rec(idx, neg_prefix):
        if idx == len(vs):
            return child_fn(-1, list(neg_prefix))
        v = vs[idx]
        left = child_fn(idx, neg_prefix + [v])
        right = rec(idx + 1, neg_prefix + [-v])
        return {"type": "node", "var": v, "pos": left, "neg": right}
    return rec(0, [])

def build_full_var_tree(vs, leaf_fn):
    """Full binary tree over vs = [v0, ..., vk-1]."""
    def rec(idx, prefix):
        if idx == len(vs):
            return leaf_fn(list(prefix))
        v = vs[idx]
        return {
            "type": "node",
            "var": v,
            "pos": rec(idx + 1, prefix + [v]),
            "neg": rec(idx + 1, prefix + [-v]),
        }
    return rec(0, [])

def run_solve_and_verify(leaf_id, lits, base_clauses, timeout_s=30, solver="cadical"):
    os.makedirs(f"{WORK_DIR}/cubes", exist_ok=True)
    os.makedirs(f"{WORK_DIR}/drat", exist_ok=True)
    os.makedirs(f"{WORK_DIR}/logs", exist_ok=True)
    cnf_path = f"{WORK_DIR}/cubes/{leaf_id}.cnf"
    drat_path = f"{WORK_DIR}/drat/{leaf_id}.drat"
    slog_path = f"{WORK_DIR}/logs/{leaf_id}.solve.log"
    tlog_path = f"{WORK_DIR}/logs/{leaf_id}.trim.log"

    n_tot = len(base_clauses) + len(lits)
    with open(cnf_path, "w") as f:
        f.write(f"p cnf 963144 {n_tot}\n")
        f.writelines(base_clauses)
        for l in lits:
            f.write(f"{l} 0\n")

    t0 = time.time()
    if solver == "cadical":
        cmd = ["nice", "-n", "10", CAD2, "-t", str(timeout_s), cnf_path, drat_path]
    else:
        cmd = ["nice", "-n", "10", KISS, f"--time={timeout_s}", cnf_path, drat_path]
    res_s = subprocess.run(cmd, stdout=open(slog_path, "w"), stderr=subprocess.STDOUT)
    solve_wall = time.time() - t0

    stxt = open(slog_path).read()
    if "s UNSATISFIABLE" not in stxt:
        # Remove incomplete drat/cnf before retry or split
        for p in (drat_path, cnf_path):
            if os.path.exists(p): os.remove(p)
        return {"leaf_id": leaf_id, "ok": False, "solver": solver, "rc": res_s.returncode, "solve_s": solve_wall}

    t1 = time.time()
    res_t = subprocess.run(
        ["nice", "-n", "10", DRAT, cnf_path, drat_path, "-t", "1200"],
        stdout=open(tlog_path, "w"), stderr=subprocess.STDOUT
    )
    trim_wall = time.time() - t1
    ttxt = open(tlog_path).read().replace("\r", "\n")
    verified = (res_t.returncode == 0) and any(line.strip() == "s VERIFIED" for line in ttxt.splitlines())
    if not verified:
        return {"leaf_id": leaf_id, "ok": False, "solver": solver, "rc": res_s.returncode,
                "trim_rc": res_t.returncode, "error": "DRAT_NOT_VERIFIED"}
    drat_bytes = os.path.getsize(drat_path)
    with open(drat_path, "rb") as df:
        drat_sha256 = hashlib.sha256(df.read()).hexdigest()
    # Remove per-leaf .cnf after drat-trim (can always rebuild from base + lits; keeps disk clean!)
    os.remove(cnf_path)
    return {
        "leaf_id": leaf_id,
        "ok": True,
        "solver": solver,
        "solve_s": round(solve_wall, 3),
        "trim_s": round(trim_wall, 3),
        "drat_bytes": drat_bytes,
        "drat_sha256": drat_sha256,
    }

def main():
    t_start = time.time()
    os.chdir(WORK_DIR)
    spec = json.load(open("r07_proved_spec.json"))
    bk0_pos = spec["bk_pos_lits"]["bk0"]
    g1 = spec["x0_s1_groups"]["to_23"]
    g2 = spec["x0_s1_groups"]["to_45"]
    assert g1 == s1_group(10, 22, 23)
    assert g2 == s1_group(10, 36, 37)

    base_clauses = (
        open("Z2K_base.cnf").readlines()
        + open("cut_tail_v2.cnf").readlines()
        + open("Z2K2_r07_units.cnf").readlines()
        + [f"{l} 0\n" for l in bk0_pos]
    )
    print(f"[r07_proved] Loaded {len(base_clauses)} base clauses for bk0", flush=True)

    # Depth 0: x0 = 10 comb tree; record explicit leaves vs folded vs canonical (0,1)
    d0_solve_tasks = []
    def d0_leaf_g2(i, pre_i):
        def inner(j, lits):
            full_ij = pre_i + lits
            if j == -1:
                lid = f"d0_neg_i{i}_g2"
                d0_solve_tasks.append((lid, full_ij))
                return {"type": "leaf", "leaf_id": lid, "lits": lits, "status": "PENDING"}
            if (i, j) in ((1, 0), (2, 3), (3, 2)):
                return {"type": "folded", "target": [0, 1], "ij": [i, j], "path_lits": full_ij}
            if (i, j) == (0, 1):
                return {"type": "expand_d1", "ij": [0, 1], "full_lits": full_ij}
            lid = f"d0_i{i}_j{j}"
            d0_solve_tasks.append((lid, full_ij))
            return {"type": "leaf", "leaf_id": lid, "lits": lits, "status": "PENDING"}
        return build_comb_tree(g2, inner)

    def d0_outer(i, pre_i):
        if i == -1:
            lid = "d0_g1_neg"
            d0_solve_tasks.append((lid, pre_i))
            return {"type": "leaf", "leaf_id": lid, "lits": pre_i, "status": "PENDING"}
        return d0_leaf_g2(i, pre_i)

    tree = build_comb_tree(g1, d0_outer)
    d0_tasks_clean = list(d0_solve_tasks)
    assert len(d0_tasks_clean) == 17, f"Expected 17 d0 explicit leaves, got {len(d0_tasks_clean)}"
    assert len({lid for lid, _ in d0_tasks_clean}) == 17

    print(f"[d=0] Solving & DRAT-verifying {len(d0_tasks_clean)} explicit leaves...", flush=True)
    results = {}
    all_task_lits = dict(d0_tasks_clean)
    with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as ex:
        futs = [ex.submit(run_solve_and_verify, lid, lits, base_clauses, 15, "cadical")
                for lid, lits in d0_tasks_clean]
        for fu in concurrent.futures.as_completed(futs):
            r = fu.result()
            assert r["ok"], f"d0 leaf failed: {r}"
            results[r["leaf_id"]] = r
    print(f"[d=0] ALL {len(d0_tasks_clean)}/{len(d0_tasks_clean)} leaves s VERIFIED ({time.time()-t_start:.1f}s)", flush=True)

    # Depth 1 under canonical (0,1): x1 = 28 = lo(2,6)
    h1 = s1_group(28, 0, 1)
    h2 = s1_group(28, 36, 37)
    u_10 = pair_vars(28, 10)
    d0_can_lits = None
    def find_d0_can(node):
        nonlocal d0_can_lits
        if node["type"] == "expand_d1":
            d0_can_lits = node["full_lits"]
        elif node["type"] == "node":
            find_d0_can(node["pos"]); find_d0_can(node["neg"])
    find_d0_can(tree)
    assert d0_can_lits == [885, -913, 918], f"Unexpected d0_can_lits: {d0_can_lits}"

    d1_tasks = []
    d1_nodes_map = {}
    def make_d1_subtree():
        def h1_fn(i, pre_i):
            if i == -1:
                lid = "d1_h1_neg"
                d1_tasks.append((lid, d0_can_lits + pre_i))
                return {"type": "leaf", "leaf_id": lid, "lits": pre_i, "status": "PENDING"}
            def h2_fn(j, pre_j):
                if j == -1:
                    lid = f"d1_i{i}_h2_neg"
                    d1_tasks.append((lid, d0_can_lits + pre_i + pre_j))
                    return {"type": "leaf", "leaf_id": lid, "lits": pre_j, "status": "PENDING"}
                def u_fn(pre_u):
                    tag = "".join("p" if x > 0 else "n" for x in pre_u)
                    lid = f"d1_i{i}_j{j}_{tag}"
                    full_lits = d0_can_lits + pre_i + pre_j + pre_u
                    d1_tasks.append((lid, full_lits))
                    node = {"type": "leaf", "leaf_id": lid, "lits": pre_u, "full_lits": full_lits, "status": "PENDING"}
                    d1_nodes_map[lid] = node
                    return node
                return build_full_var_tree(u_10, u_fn)
            return build_comb_tree(h2, h2_fn)
        return build_comb_tree(h1, h1_fn)

    d1_subtree = make_d1_subtree()
    def plug_d1(node):
        if node["type"] == "expand_d1":
            return d1_subtree
        if node["type"] == "node":
            node["pos"] = plug_d1(node["pos"])
            node["neg"] = plug_d1(node["neg"])
        return node
    tree = plug_d1(tree)
    all_task_lits.update(d1_tasks)

    print(f"[d=1] Solving {len(d1_tasks)} leaves (CaDiCaL -t 45)...", flush=True)
    d1_hard = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as ex:
        futs = [ex.submit(run_solve_and_verify, lid, lits, base_clauses, 45, "cadical")
                for lid, lits in d1_tasks]
        for fu in concurrent.futures.as_completed(futs):
            r = fu.result()
            if r["ok"]:
                results[r["leaf_id"]] = r
            else:
                d1_hard.append(r["leaf_id"])
    print(f"[d=1] Certified {len(d1_tasks)-len(d1_hard)}/{len(d1_tasks)}; expanding {len(d1_hard)} leaves at d=2 (x2=20) ({time.time()-t_start:.1f}s)", flush=True)

    # Depth 2 under each d1_hard leaf: x2 = 20 = lo(1,6)
    k1 = s1_group(20, 22, 23)
    k2 = s1_group(20, 36, 37)
    v_20 = pair_vars(20, 10) + pair_vars(20, 28)

    d2_tasks = []
    d2_nodes_map = {}
    for parent_id in sorted(d1_hard):
        pnode = d1_nodes_map[parent_id]
        p_lits = pnode["full_lits"]
        def make_d2_subtree(pid, plits):
            def k1_fn(i, pre_i):
                if i == -1:
                    lid = f"{pid}_d2_k1_neg"
                    d2_tasks.append((lid, plits + pre_i))
                    return {"type": "leaf", "leaf_id": lid, "lits": pre_i, "status": "PENDING"}
                def k2_fn(j, pre_j):
                    if j == -1:
                        lid = f"{pid}_d2_i{i}_k2_neg"
                        d2_tasks.append((lid, plits + pre_i + pre_j))
                        return {"type": "leaf", "leaf_id": lid, "lits": pre_j, "status": "PENDING"}
                    def v_fn(pre_v):
                        tag = "".join("p" if x > 0 else "n" for x in pre_v)
                        lid = f"{pid}_d2_i{i}_j{j}_{tag}"
                        full_lits = plits + pre_i + pre_j + pre_v
                        d2_tasks.append((lid, full_lits))
                        nd = {"type": "leaf", "leaf_id": lid, "lits": pre_v, "full_lits": full_lits, "status": "PENDING"}
                        d2_nodes_map[lid] = nd
                        return nd
                    return build_full_var_tree(v_20, v_fn)
                return build_comb_tree(k2, k2_fn)
            return build_comb_tree(k1, k1_fn)
        sub = make_d2_subtree(parent_id, p_lits)
        # Replace pnode in-place
        pnode.clear()
        pnode.update(sub)
    all_task_lits.update(d2_tasks)

    print(f"[d=2] Solving {len(d2_tasks)} leaves (CaDiCaL -t 30)...", flush=True)
    d2_retry = []
    done_cnt = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as ex:
        futs = [ex.submit(run_solve_and_verify, lid, lits, base_clauses, 30, "cadical")
                for lid, lits in d2_tasks]
        for fu in concurrent.futures.as_completed(futs):
            done_cnt += 1
            r = fu.result()
            if r["ok"]:
                results[r["leaf_id"]] = r
            else:
                d2_retry.append(r["leaf_id"])
            if done_cnt % 250 == 0 or done_cnt == len(d2_tasks):
                print(f"  [d=2 wave1] {done_cnt}/{len(d2_tasks)}, retry={len(d2_retry)} ({time.time()-t_start:.1f}s)", flush=True)

    # Retry d2_retry with CaDiCaL -t 180
    if d2_retry:
        print(f"[d=2 wave2] Retrying {len(d2_retry)} leaves with CaDiCaL -t 180...", flush=True)
        task_dict = dict(d2_tasks)
        d2_kissat = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as ex:
            futs = [ex.submit(run_solve_and_verify, lid, task_dict[lid], base_clauses, 180, "cadical")
                    for lid in d2_retry]
            for fu in concurrent.futures.as_completed(futs):
                r = fu.result()
                if r["ok"]:
                    results[r["leaf_id"]] = r
                else:
                    d2_kissat.append(r["leaf_id"])
        print(f"[d=2 wave2] Done; remaining={len(d2_kissat)} ({time.time()-t_start:.1f}s)", flush=True)

        # Fallback to Kissat 4.0.4 --time=300
        d2_d3 = []
        if d2_kissat:
            print(f"[d=2 wave3] Running {len(d2_kissat)} leaves with Kissat --time=300...", flush=True)
            with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as ex:
                futs = [ex.submit(run_solve_and_verify, lid, task_dict[lid], base_clauses, 300, "kissat")
                        for lid in d2_kissat]
                for fu in concurrent.futures.as_completed(futs):
                    r = fu.result()
                    if r["ok"]:
                        results[r["leaf_id"]] = r
                    else:
                        d2_d3.append(r["leaf_id"])
            print(f"[d=2 wave3] Done; need d=3 split={len(d2_d3)} ({time.time()-t_start:.1f}s)", flush=True)

        # Fallback d=3 split on x3 = 34 = lo(3,6) if ANY leaf survived Kissat 300s
        if d2_d3:
            m1 = s1_group(34, 0, 1)
            m2 = s1_group(34, 36, 37)
            w_34 = pair_vars(34, 10) + pair_vars(34, 28) + pair_vars(34, 20)
            d3_tasks = []
            for pid in d2_d3:
                pnode = d2_nodes_map[pid]
                plits = pnode["full_lits"]
                def make_d3(pid0, pl0):
                    def m1_fn(i, pre_i):
                        if i == -1:
                            lid = f"{pid0}_d3_m1_neg"
                            d3_tasks.append((lid, pl0 + pre_i))
                            return {"type": "leaf", "leaf_id": lid, "lits": pre_i, "status": "PENDING"}
                        def m2_fn(j, pre_j):
                            if j == -1:
                                lid = f"{pid0}_d3_i{i}_m2_neg"
                                d3_tasks.append((lid, pl0 + pre_i + pre_j))
                                return {"type": "leaf", "leaf_id": lid, "lits": pre_j, "status": "PENDING"}
                            def w_fn(pre_w):
                                tag = "".join("p" if x > 0 else "n" for x in pre_w)
                                lid = f"{pid0}_d3_i{i}_j{j}_{tag}"
                                d3_tasks.append((lid, pl0 + pre_i + pre_j + pre_w))
                                return {"type": "leaf", "leaf_id": lid, "lits": pre_w, "status": "PENDING"}
                            return build_full_var_tree(w_34, w_fn)
                        return build_comb_tree(m2, m2_fn)
                    return build_comb_tree(m1, m1_fn)
                sub = make_d3(pid, plits)
                pnode.clear()
                pnode.update(sub)
            all_task_lits.update(d3_tasks)
            print(f"[d=3] Solving {len(d3_tasks)} leaves (CaDiCaL -t 180)...", flush=True)
            with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as ex:
                futs = [ex.submit(run_solve_and_verify, lid, lits, base_clauses, 180, "cadical")
                        for lid, lits in d3_tasks]
                for fu in concurrent.futures.as_completed(futs):
                    r = fu.result()
                    assert r["ok"], f"d3 leaf failed: {r}"
                    results[r["leaf_id"]] = r

    # Annotate final tree cleanly, verifying exact tree paths == solved literal lists
    leaf_count = 0
    folded_count = 0
    manifest_rows = []
    def finalize(node, acc_lits):
        nonlocal leaf_count, folded_count
        if node["type"] == "folded":
            folded_count += 1
            assert acc_lits == node["path_lits"], f"Folded path mismatch: {acc_lits} != {node['path_lits']}"
            out_fold = {"type": "folded", "target": node["target"], "ij": node["ij"], "path_lits": acc_lits}
            manifest_rows.append(("bk0_folded", f"fold_{node['ij'][0]}_{node['ij'][1]}", "symmetry_fold", "-", "-", "-", "-", f"FOLDED_TO_{node['target']}", " ".join(map(str, acc_lits))))
            return out_fold
        if node["type"] == "leaf":
            leaf_count += 1
            lid = node["leaf_id"]
            assert lid in results and results[lid]["ok"], f"Unverified leaf {lid}"
            assert acc_lits == all_task_lits[lid], f"Path mismatch for {lid}: {acc_lits} != {all_task_lits[lid]}"
            r = results[lid]
            manifest_rows.append(("bk0_leaf", lid, r["solver"], str(r["solve_s"]), str(r["trim_s"]), str(r["drat_bytes"]), r["drat_sha256"], "s VERIFIED", " ".join(map(str, acc_lits))))
            return {
                "type": "leaf",
                "leaf_id": lid,
                "path_lits": acc_lits,
                "solver": r["solver"],
                "solve_s": r["solve_s"],
                "trim_s": r["trim_s"],
                "drat_bytes": r["drat_bytes"],
                "drat_sha256": r["drat_sha256"],
                "drat_file": f"drat/{lid}.drat",
                "status": "VERIFIED",
            }
        assert node["type"] == "node" and node["var"] > 0
        v = node["var"]
        return {
            "type": "node",
            "var": v,
            "pos": finalize(node["pos"], acc_lits + [v]),
            "neg": finalize(node["neg"], acc_lits + [-v]),
        }

    final_tree = finalize(tree, [])
    assert folded_count == 3, f"Expected 3 folded leaves, got {folded_count}"
    assert leaf_count == len(results), f"Leaf count {leaf_count} != results {len(results)}"

    # Verify bk1 and bk2 logs & DRAT hashes on disk and include in MANIFEST_R07_PROVED.tsv
    bk_extra_rows = []
    for bk in ("bk1", "bk2"):
        stxt = open(f"{bk}_solve.log").read()
        ttxt = open(f"{bk}_trim.log").read().replace("\r", "\n")
        assert "s UNSATISFIABLE" in stxt, f"{bk}_solve.log missing s UNSATISFIABLE"
        assert any(line.strip() == "s VERIFIED" for line in ttxt.splitlines()), f"{bk}_trim.log missing s VERIFIED"
        dbytes = os.path.getsize(f"{bk}.drat")
        dsha = hashlib.sha256(open(f"{bk}.drat", "rb").read()).hexdigest()
        plits = " ".join(str(x) for x in spec["bk_pos_lits"][bk])
        bk_extra_rows.append((bk, bk, "cadical", "-", "-", str(dbytes), dsha, "s VERIFIED", plits))

    out = {
        "bk0_pos_lits": bk0_pos,
        "canonical_d0_lits": d0_can_lits,
        "folded_count": folded_count,
        "verified_leaf_count": leaf_count,
        "total_drat_bytes": sum(r["drat_bytes"] for r in results.values()),
        "wall_s": round(time.time() - t_start, 2),
        "tree": final_tree,
    }
    open("r07_bk0_tree.json", "w").write(json.dumps(out, indent=2))

    with open("MANIFEST_R07_PROVED.tsv", "w") as mf:
        mf.write("branch\tid\tsolver\tsolve_s\ttrim_s\tdrat_bytes\tdrat_sha256\tstatus\tlits\n")
        for row in bk_extra_rows + manifest_rows:
            mf.write("\t".join(row) + "\n")

    subprocess.run(
        "sha256sum Z2K_base.cnf cut_tail_v2.cnf Z2K2_r07_units.cnf bk0_pos6.txt bk1_pos6.txt bk2_pos6.txt bk1.drat bk2.drat r07_bk0_tree.json MANIFEST_R07_PROVED.tsv drat/*.drat > SHA256SUMS",
        shell=True, check=True,
    )
    print(f"[DONE] verified_leaves={leaf_count}, folded={folded_count}, total_drat_MB={out['total_drat_bytes']/1e6:.1f}, wall={out['wall_s']}s", flush=True)

if __name__ == "__main__":
    main()
