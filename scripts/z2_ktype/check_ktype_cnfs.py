#!/usr/bin/env python3
"""Manifest and K-unit check of the 29 K-type CNFs (Track B, stage 1).

Checks byte-identity, headers, clause counts, and K-unit variable layout against
Conway/Z2Quotient.lean, Conway/Z2CNF.lean, and Conway/Z2KTypeDefs.lean.
Standard library only.
"""
import argparse
import ast
import hashlib
import os
import re
import sys

DEFAULT_DIR = "/Users/antoniomachuca/conway_scratch/z2_ktype_20261029"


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


def load_quotient_tables(repo_root):
    q_path = os.path.join(repo_root, "Conway/Z2Quotient.lean")
    with open(q_path, "r", encoding="utf-8") as f:
        content = f.read()
    repTab_q = parse_lean_table(content, "repTab")
    orbTab_q = parse_lean_table(content, "orbTab")
    assert len(repTab_q) == 42, f"Expected 42 repTab entries in Z2Quotient, got {len(repTab_q)}"
    assert len(orbTab_q) == 84, f"Expected 84 orbTab entries in Z2Quotient, got {len(orbTab_q)}"
    return repTab_q, orbTab_q


def load_ktype_repTab(repo_root):
    defs_path = os.path.join(repo_root, "Conway/Z2KTypeDefs.lean")
    with open(defs_path, "r", encoding="utf-8") as f:
        content = f.read()
    repTab_k = parse_lean_table(content, "repTab")
    assert len(repTab_k) == 29, f"Expected 29 repTab rows in Z2KTypeDefs, got {len(repTab_k)}"
    assert all(len(r) == 21 for r in repTab_k), "Expected 21 bools per row in repTab"
    return repTab_k


def xvar(y, z):
    return 1 + y * 84 + z if y <= z else 1 + z * 84 + y


def file_stats(path, chunk_size=1024 * 1024):
    h = hashlib.sha256()
    size = 0
    lines = 0
    with open(path, "rb") as f:
        while True:
            chunk = f.read(chunk_size)
            if not chunk:
                break
            size += len(chunk)
            lines += chunk.count(b"\n")
            h.update(chunk)
    return size, lines, h.hexdigest()


def streams_equal(stream1, stream2, chunk_size=1024 * 1024):
    buf1 = b""
    buf2 = b""
    it1 = iter(stream1)
    it2 = iter(stream2)
    done1 = False
    done2 = False
    while True:
        while len(buf1) < chunk_size and not done1:
            try:
                buf1 += next(it1)
            except StopIteration:
                done1 = True
        while len(buf2) < chunk_size and not done2:
            try:
                buf2 += next(it2)
            except StopIteration:
                done2 = True
        n = min(len(buf1), len(buf2))
        if n == 0:
            return done1 and done2 and len(buf1) == 0 and len(buf2) == 0
        if buf1[:n] != buf2[:n]:
            return False
        buf1 = buf1[n:]
        buf2 = buf2[n:]


def stream_file_after_first_line(path, chunk_size=1024 * 1024):
    with open(path, "rb") as f:
        _ = f.readline()
        while True:
            chunk = f.read(chunk_size)
            if not chunk:
                break
            yield chunk


def stream_concat(file_paths, chunk_size=1024 * 1024):
    for p in file_paths:
        with open(p, "rb") as f:
            while True:
                chunk = f.read(chunk_size)
                if not chunk:
                    break
                yield chunk


def parse_export_stdout(stdout_path):
    # wrote PATH  p cnf V C  K [e1, e2, ...]  units U
    info = {}
    if not os.path.exists(stdout_path):
        return info
    with open(stdout_path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            m = re.search(r"wrote\s+(\S+)\s+(?:p cnf (\d+) (\d+)\s+)?(?:clauses (\d+)\s+)?(?:K (\[.*?\])\s+)?(?:units (\d+))?", line)
            if m:
                p = m.group(1)
                basename = os.path.basename(p)
                v = int(m.group(2)) if m.group(2) else None
                c = int(m.group(3)) if m.group(3) else (int(m.group(4)) if m.group(4) else None)
                k_list = ast.literal_eval(m.group(5)) if m.group(5) else None
                u = int(m.group(6)) if m.group(6) else None
                info[basename] = {"v": v, "c": c, "k": k_list, "u": u}
    return info


def main():
    parser = argparse.ArgumentParser(description="Check K-type CNFs.")
    parser.add_argument("--dir", default=DEFAULT_DIR, help="Directory containing CNFs")
    parser.add_argument("--range", nargs=2, type=int, default=[0, 29], metavar=("A", "B"), help="Range of r to check (A..B-1)")
    args = parser.parse_args()

    cnf_dir = args.dir
    r_start, r_end = args.range
    repo_root = get_repo_root()

    print(f"Checking CNFs in {cnf_dir} for r in {r_start}..{r_end - 1}...")

    # Load tables
    repTab_q, orbTab_q = load_quotient_tables(repo_root)
    repTab_k = load_ktype_repTab(repo_root)

    # Mirror orbit definitions
    rep = [repTab_q[o] % 84 for o in range(42)]

    # flip84
    orbit_map = {}
    for y in range(84):
        orbit_map.setdefault(orbTab_q[y], []).append(y)
    assert len(orbit_map) == 42, f"Expected 42 orbits, got {len(orbit_map)}"
    for o, members in orbit_map.items():
        assert len(members) == 2, f"Orbit {o} does not have exactly 2 members: {members}"

    flip84 = {}
    for y in range(84):
        members = orbit_map[orbTab_q[y]]
        other = [m for m in members if m != y]
        assert len(other) == 1
        flip84[y] = other[0]

    # lo, hi, ka, kb
    ka = []
    kb = []
    for c in range(21):
        loc = 2 * c
        hic = 2 * c + 1
        ka.append(xvar(rep[loc], rep[hic]))
        kb.append(xvar(rep[loc], flip84[rep[hic]]))

    # Check 4: The 29 K-type rows are pairwise distinct, non-decreasing edge count
    assert len(set(tuple(r) for r in repTab_k)) == 29, "The 29 K-type rows are not pairwise distinct!"
    edge_counts = [sum(r) for r in repTab_k]
    assert edge_counts == sorted(edge_counts), "K-type edge counts are not in non-decreasing order!"

    # Exporter stdout
    stdout_info = parse_export_stdout(os.path.join(cnf_dir, "export_stdout.txt"))

    # Base and cut_tail stats
    base_path = os.path.join(cnf_dir, "Z2K_base.cnf")
    cuttail_path = os.path.join(cnf_dir, "cut_tail.cnf")

    assert os.path.exists(base_path), f"Missing {base_path}"
    assert os.path.exists(cuttail_path), f"Missing {cuttail_path}"

    base_size, base_lines, base_sha = file_stats(base_path)
    cuttail_size, cuttail_lines, cuttail_sha = file_stats(cuttail_path)

    # Check each r in range
    full_manifest = []
    units_manifest = []

    for r in range(29):
        rNN = f"{r:02d}"
        units_name = f"Z2K_r{rNN}_units.cnf"
        full_name = f"Z2K_r{rNN}.cnf"
        units_path = os.path.join(cnf_dir, units_name)
        full_path = os.path.join(cnf_dir, full_name)

        assert os.path.exists(units_path), f"Missing {units_path}"
        assert os.path.exists(full_path), f"Missing {full_path}"

        # Check 3: K-units
        row = repTab_k[r]
        expected_k_edges = [c for c in range(21) if row[c]]
        expected_unit_lines = []
        for c in range(21):
            if row[c]:
                expected_unit_lines.append(f"{ka[c]} 0\n")
                expected_unit_lines.append(f"{kb[c]} 0\n")
            else:
                expected_unit_lines.append(f"-{ka[c]} -{kb[c]} 0\n")

        with open(units_path, "r", encoding="utf-8") as uf:
            actual_unit_lines = uf.readlines()

        assert actual_unit_lines == expected_unit_lines, f"Units file mismatch for r={r}"

        # Check export_stdout.txt if present
        if full_name in stdout_info:
            out_k = stdout_info[full_name]["k"]
            out_u = stdout_info[full_name]["u"]
            if out_k is not None:
                assert out_k == expected_k_edges, f"export_stdout K list mismatch for r={r}: {out_k} != {expected_k_edges}"
            if out_u is not None:
                assert out_u == len(expected_unit_lines), f"export_stdout units count mismatch for r={r}: {out_u} != {len(expected_unit_lines)}"

        # Stats for units
        u_size, u_lines, u_sha = file_stats(units_path)
        assert u_lines == len(expected_unit_lines), f"Units line count mismatch for r={r}"
        units_manifest.append({
            "file": units_name,
            "header": "-",
            "lines": u_lines,
            "bytes": u_size,
            "sha": u_sha,
            "k_edges": "-"
        })

        if r_start <= r < r_end:
            # Check 1: Streaming byte-identity
            # Z2K_rNN.cnf is byte-identical to header + base + cut_tail + units
            with open(full_path, "rb") as ff:
                header_line = ff.readline().decode("utf-8")

            # Check 2: Header format p cnf V C
            hm = re.match(r"^p cnf (\d+) (\d+)\s*$", header_line.strip())
            assert hm, f"Invalid header in {full_name}: {header_line.strip()}"
            v_val = int(hm.group(1))
            c_val = int(hm.group(2))
            assert v_val == 963144, f"Variable count mismatch in {full_name}: {v_val} != 963144"
            expected_c = base_lines + cuttail_lines + u_lines
            assert c_val == expected_c, f"Clause count mismatch in {full_name}: {c_val} != {expected_c}"

            # Stream compare
            stream1 = stream_file_after_first_line(full_path)
            stream2 = stream_concat([base_path, cuttail_path, units_path])
            assert streams_equal(stream1, stream2), f"Byte identity check failed for {full_name}!"

            f_size, f_lines, f_sha = file_stats(full_path)
            assert f_lines == c_val + 1, f"Total lines mismatch in {full_name}: {f_lines} != {c_val + 1}"

            full_manifest.append({
                "file": full_name,
                "header": header_line.strip(),
                "lines": c_val,
                "bytes": f_size,
                "sha": f_sha,
                "k_edges": str(expected_k_edges)
            })
            print(f"r{rNN}: verified byte-identity, header ({header_line.strip()}), {c_val} clauses, sha256={f_sha[:16]}...")
        else:
            # If not in range, still compute stats for manifest if needed
            with open(full_path, "rb") as ff:
                header_line = ff.readline().decode("utf-8")
            hm = re.match(r"^p cnf (\d+) (\d+)\s*$", header_line.strip())
            c_val = int(hm.group(2)) if hm else 0
            f_size, f_lines, f_sha = file_stats(full_path)
            full_manifest.append({
                "file": full_name,
                "header": header_line.strip(),
                "lines": c_val,
                "bytes": f_size,
                "sha": f_sha,
                "k_edges": str(expected_k_edges)
            })

    # Prepare markdown table
    all_rows = []
    # 29 full files
    for m in full_manifest:
        all_rows.append(m)
    # Z2K_base.cnf
    all_rows.append({
        "file": "Z2K_base.cnf",
        "header": "-",
        "lines": base_lines,
        "bytes": base_size,
        "sha": base_sha,
        "k_edges": "-"
    })
    # cut_tail.cnf
    all_rows.append({
        "file": "cut_tail.cnf",
        "header": "-",
        "lines": cuttail_lines,
        "bytes": cuttail_size,
        "sha": cuttail_sha,
        "k_edges": "-"
    })
    # 29 units files
    for u in units_manifest:
        all_rows.append(u)

    table_lines = [
        "| File | p cnf Header | Clause Lines | Bytes | SHA-256 | K Edge List |",
        "| --- | --- | ---: | ---: | --- | --- |"
    ]
    for row in all_rows:
        table_lines.append(
            f"| `{row['file']}` | `{row['header']}` | {row['lines']} | {row['bytes']} | `{row['sha']}` | `{row['k_edges']}` |"
        )

    table_md = "\n".join(table_lines) + "\n"

    # Write cnf_manifest.md
    manifest_dir = os.path.join(repo_root, "scripts/z2_ktype/logs")
    os.makedirs(manifest_dir, exist_ok=True)
    manifest_path = os.path.join(manifest_dir, "cnf_manifest.md")
    with open(manifest_path, "w", encoding="utf-8") as f:
        f.write("# K-Type CNF Manifest\n\n")
        f.write(table_md)
    print(f"Wrote manifest to {manifest_path}")

    # Output table to stdout
    print("\n" + table_md)
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
