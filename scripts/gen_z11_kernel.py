#!/usr/bin/env python3
"""Emit the kernel certificate that `Z11Kernel.search 200 … goal 9` is empty.

The enumerator matches Conway/Z11Kernel.lean.  A state whose recursion has at most
LIMIT nodes becomes one `decide +kernel` leaf.  Larger states become one rewrite
step to their children.  Children are proved before parents.

Usage: python3 scripts/gen_z11_kernel.py [OUT_DIR [AUX_DIR]]
OUT_DIR (default Conway/Z11Kernel) receives the modules; every *.lean file already
in it is deleted first.  AUX_DIR (default scratch/z11_kernel) receives
build_order.txt (modules in dependency order, one `lake build` each) and root_id.txt.
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "Conway" / "Z11Kernel"
AUX = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else ROOT / "scratch" / "z11_kernel"
LIMIT = 2000
P6 = [6**i for i in range(9)]


def digit(row, i):
    return (row // P6[i]) % 6


def max_s(col, diag):
    return sum((4 if k == diag else 5) for k in range(col, 9))


def max_q(col, diag):
    return sum((20 if k == diag else 25) for k in range(col, 9))


def dot_max(col, diag, row):
    return sum((4 if k == diag else 5) * digit(row, k) for k in range(col, 9))


def row_open(prev, col, rem_s, rem_q, needs):
    i = len(prev)
    if rem_s > max_s(col, i) or rem_q > max_q(col, i):
        return False
    for t, n in enumerate(needs):
        if n > dot_max(col, i, prev[t]):
            return False
    return True


def step(v, prev, col, acc, rem_s, rem_q, cap, needs):
    i = len(prev)
    add = v * v + (v if col == i else 0)
    if col == i and v not in (0, 2, 4):
        return None
    if i == 0 and col != 0 and v > cap:
        return None
    if v > rem_s or add > rem_q:
        return None
    out = []
    for t, n in enumerate(needs):
        prod = v * digit(prev[t], col)
        if prod > n:
            return None
        out.append(n - prod)
    cap2 = v if (i == 0 and col != 0) else cap
    return (col + 1, acc + v * P6[col], rem_s - v, rem_q - add, cap2, tuple(out))


def prep(prev):
    i = len(prev)
    acc = 0
    rem_s = 14
    rem_q = 34
    needs = []
    for j in range(i):
        v = digit(prev[j], i)
        nxt = []
        for r, n in enumerate(needs):
            prod = v * digit(prev[r], j)
            if prod > n:
                return None
            nxt.append(n - prod)
        needs = nxt
        base = sum(digit(acc, k) * digit(prev[j], k) for k in range(j))
        sub = v + base + v * digit(prev[j], j)
        if sub > 22:
            return None
        needs.append(22 - sub)
        acc += v * P6[j]
        rem_s -= v
        rem_q -= v * v
    return acc, rem_s, rem_q, tuple(needs)


def lean_list(xs):
    return "[" + ", ".join(str(int(x)) for x in xs) + "]"


def call(fuel, prev, col, acc, rem_s, rem_q, cap, needs):
    return (
        f"search {fuel} {lean_list(prev)} {col} {acc} {rem_s} {rem_q} {cap} 9 "
        f"{lean_list(needs)}"
    )


memo = {}


def size(fuel, prev, col, acc, rem_s, rem_q, cap, needs):
    key = (fuel, prev, col, acc, rem_s, rem_q, cap, needs)
    hit = memo.get(key)
    if hit is not None:
        return hit
    if fuel == 0:
        raise SystemExit("fuel exhausted at " + str(key))
    if col >= 9:
        if not (rem_s == 0 and rem_q == 0 and all(n == 0 for n in needs)):
            memo[key] = 1
            return 1
        prev2 = prev + (acc,)
        if len(prev2) == 9:
            raise SystemExit("solver found a matrix")
        pr = prep(prev2)
        if pr is None:
            memo[key] = 1
            return 1
        a, s, q, nd = pr
        total = 1 + size(fuel - 1, prev2, len(prev2), a, s, q, 5, nd)
        memo[key] = total
        return total
    if not row_open(prev, col, rem_s, rem_q, needs):
        memo[key] = 1
        return 1
    total = 1
    for v in range(6):
        st = step(v, prev, col, acc, rem_s, rem_q, cap, needs)
        if st is None:
            continue
        c, a, s, q, cp, nd = st
        total += size(fuel - 1, prev, c, a, s, q, cp, nd)
    memo[key] = total
    return total


nodes = []
index = {}


def get_id(fuel, prev, col, acc, rem_s, rem_q, cap, needs):
    key = (fuel, prev, col, acc, rem_s, rem_q, cap, needs)
    if key in index:
        return index[key]
    n = size(*key)
    nid = len(nodes)
    index[key] = nid
    node = {
        "id": nid,
        "key": key,
        "n": n,
        "kind": None,
        "children": [],
        "prep": None,
    }
    nodes.append(node)
    if n <= LIMIT:
        node["kind"] = "leaf"
        return nid
    if col >= 9:
        prev2 = prev + (acc,)
        pr = prep(prev2)
        if pr is None or len(prev2) == 9:
            raise SystemExit("completion split on a terminal state")
        a, s, q, nd = pr
        node["kind"] = "comp"
        node["prep"] = (prev2, a, s, q, nd)
        node["children"] = [get_id(fuel - 1, prev2, len(prev2), a, s, q, 5, nd)]
        return nid
    node["kind"] = "branch"
    kids = []
    for v in range(6):
        st = step(v, prev, col, acc, rem_s, rem_q, cap, needs)
        if st is None:
            kids.append(None)
        else:
            c, a, s, q, cp, nd = st
            kids.append(get_id(fuel - 1, prev, c, a, s, q, cp, nd))
    node["children"] = kids
    return nid


def thm_name(node):
    if node["kind"] == "leaf":
        return f"leaf_{node['id']}"
    return f"empty_{node['id']}"


def mod_name(node):
    if node["kind"] == "leaf":
        return f"L{node['id']}"
    return f"E{node['id']}"


def header(imports):
    lines = ["import Conway.Z11Kernel"]
    lines.extend(imports)
    lines.append("")
    lines.append("namespace Matrix99.Z11Kernel")
    lines.append("")
    lines.append("set_option maxHeartbeats 800000000")
    lines.append("set_option maxRecDepth 10000")
    lines.append("set_option Elab.async false")
    lines.append("set_option linter.unusedVariables false")
    lines.append("")
    return "\n".join(lines)


def emit_leaf(node):
    fuel, prev, col, acc, rem_s, rem_q, cap, needs = node["key"]
    body = header([])
    body += (
        f"theorem {thm_name(node)} : {call(fuel, prev, col, acc, rem_s, rem_q, cap, needs)} = [] := by\n"
        f"  decide +kernel\n"
    )
    return body


def emit_branch(node):
    fuel, prev, col, acc, rem_s, rem_q, cap, needs = node["key"]
    kids = node["children"]
    imports = []
    for kid in kids:
        if kid is None:
            continue
        imports.append(f"import Conway.Z11Kernel.{mod_name(nodes[kid])}")
    parts = [header(imports)]
    parts.append(
        f"theorem open_{node['id']} : rowOpen {lean_list(prev)} {col} {acc} {rem_s} {rem_q} "
        f"{lean_list(needs)} = true := by\n  decide +kernel\n"
    )
    nest_bits = []
    rw_steps = []
    rw_kids = []
    for v, kid in enumerate(kids):
        st = step(v, prev, col, acc, rem_s, rem_q, cap, needs)
        if st is None:
            parts.append(
                f"theorem step_{node['id']}_{v} : step {v} {lean_list(prev)} {col} {acc} "
                f"{rem_s} {rem_q} {cap} {lean_list(needs)} = none := by\n  decide +kernel\n"
            )
            nest_bits.append("[]")
        else:
            c, a, s, q, cp, nd = st
            some = f"some ({c}, {a}, {s}, {q}, {cp}, {lean_list(nd)})"
            parts.append(
                f"theorem step_{node['id']}_{v} : step {v} {lean_list(prev)} {col} {acc} "
                f"{rem_s} {rem_q} {cap} {lean_list(needs)} = {some} := by\n  decide +kernel\n"
            )
            nest_bits.append(call(fuel - 1, prev, c, a, s, q, cp, nd))
            rw_kids.append(thm_name(nodes[kid]))
        rw_steps.append(f"step_{node['id']}_{v}")
    expr = nest_bits[0]
    for bit in nest_bits[1:]:
        expr = f"({expr} ++ {bit})"
    # The rewrite closes `search = nested`, then the child rewrites send the nested
    # form to nils.  State the nested form and rewrite it to [].
    parts.append(
        f"theorem shape_{node['id']} : {call(fuel, prev, col, acc, rem_s, rem_q, cap, needs)} =\n"
        f"    {expr} := by\n"
        f"  rw [search.eq_2]\n"
        f"  rw [if_neg (by decide : ¬ ({col} : Nat) ≥ 9)]\n"
        f"  conv => lhs; zeta\n"
        f"  rw [open_{node['id']}]\n"
        f"  rw [if_neg (by decide : ¬ ((true : Bool) = false))]\n"
        f"  rw [{', '.join(rw_steps)}]\n"
    )
    kid_rw = ", ".join(rw_kids)
    parts.append(
        f"theorem {thm_name(node)} : {call(fuel, prev, col, acc, rem_s, rem_q, cap, needs)} = [] := by\n"
        f"  rw [shape_{node['id']}]\n"
        + (f"  rw [{kid_rw}]\n" if kid_rw else "")
        + "  rfl\n"
    )
    return "\n".join(parts)


def emit_comp(node):
    fuel, prev, col, acc, rem_s, rem_q, cap, needs = node["key"]
    prev2, a, s, q, nd = node["prep"]
    child = nodes[node["children"][0]]
    body = header([f"import Conway.Z11Kernel.{mod_name(child)}"])
    body += (
        f"theorem prep_{node['id']} : prep {lean_list(prev2)} = "
        f"some ({a}, {s}, {q}, {lean_list(nd)}) := by\n  decide +kernel\n\n"
    )
    body += (
        f"theorem {thm_name(node)} : {call(fuel, prev, col, acc, rem_s, rem_q, cap, needs)} = [] := by\n"
        f"  rw [search.eq_2]\n"
        f"  rw [if_pos (by decide : ({col} : Nat) ≥ 9)]\n"
        f"  conv => lhs; zeta\n"
        f"  rw [if_pos (by decide : (({rem_s} == 0 && {rem_q} == 0 && allZero {lean_list(needs)}) = true))]\n"
        f"  have happ : ({lean_list(prev)} ++ [{acc}]) = {lean_list(prev2)} := rfl\n"
        f"  rw [happ]\n"
        f"  have hlen : (({lean_list(prev2)}).length == 9) = false := by decide\n"
        f"  rw [hlen]\n"
        f"  rw [if_neg (by decide : ¬ ((false : Bool) = true))]\n"
        f"  rw [prep_{node['id']}]\n"
        f"  rw [search_of_prep_some]\n"
        f"  have hcol : ({lean_list(prev2)}).length = {len(prev2)} := rfl\n"
        f"  rw [hcol]\n"
        f"  rw [{thm_name(child)}]\n"
    )
    return body


def main():
    if OUT.exists():
        for old in OUT.glob("*.lean"):
            old.unlink()
    OUT.mkdir(parents=True, exist_ok=True)
    root = get_id(200, (), 0, 0, 14, 34, 5, ())
    kinds = {}
    min_fuel = 999
    max_leaf = 0
    for node in nodes:
        kinds[node["kind"]] = kinds.get(node["kind"], 0) + 1
        min_fuel = min(min_fuel, node["key"][0])
        if node["kind"] == "leaf":
            max_leaf = max(max_leaf, node["n"])
    print("root", root, "nodes", size(200, (), 0, 0, 14, 34, 5, ()), "certs", kinds, "min_fuel", min_fuel, "max_leaf", max_leaf)
    for node in nodes:
        if node["kind"] == "leaf":
            text = emit_leaf(node)
        elif node["kind"] == "branch":
            text = emit_branch(node)
        else:
            text = emit_comp(node)
        (OUT / f"{mod_name(node)}.lean").write_text(text)

    order = []
    seen = set()

    def post(nid):
        if nid in seen:
            return
        seen.add(nid)
        node = nodes[nid]
        for kid in node["children"]:
            if kid is not None:
                post(kid)
        order.append(f"Conway.Z11Kernel.{mod_name(node)}")

    post(root)
    AUX.mkdir(parents=True, exist_ok=True)
    (AUX / "build_order.txt").write_text("\n".join(order) + "\n")
    (AUX / "root_id.txt").write_text(
        f"{root}\nConway.Z11Kernel.{mod_name(nodes[root])}\n{thm_name(nodes[root])}\n"
    )
    print("wrote", len(order), "files; root", mod_name(nodes[root]), thm_name(nodes[root]))


if __name__ == "__main__":
    main()
