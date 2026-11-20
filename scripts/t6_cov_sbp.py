#!/usr/bin/env python3
"""Append Cov-orbit gauge and lex-order clauses to a cnfT6N DIMACS file.

EXPLORED symmetry breaking for the hT6 search. Nothing in this file is a
proof. A solver verdict on the output CNF is not a DRAT-checked result, and
it does not change the status of hT6.

Variable layout, copied from Conway/Z3FpfCNFT27.lean:

    xvar(i, j, s) = 1 + 3*(i*33 + j) + s    for i < j, s in {0,1,2}
    dvar(i)       = 3169 + i
    litOf(i, j, s):
        i == j and s == 0 -> 0          (skipped; never emitted)
        i == j and s != 0 -> dvar(i)
        i < j             -> xvar(i, j, s)
        i > j             -> xvar(j, i, neg(s))
    neg on Fin 3: 0 -> 0, 1 -> 2, 2 -> 1.

The DIMACS header variable count is preserved. Only clauses are appended.

Gauge (no auxiliary variables). P(n) = [1, n] U [6, 17-n], ordered by index.
Cov(n) = W U F, W = [n+1, 5], F = [18-n, 32]. For each j in Cov(n), each
p in P, and each s in {1, 2}:

    ~S(p,j,s) \\/ S(p,j,0) \\/ \\/_{p' < p, s' in {0,1,2}} S(p',j,s')

Order. Inside W and inside F, consecutive orbits j < j' have lexicographically
non-decreasing P-profiles. The profile of j is the 36 bits S(p,j,s) with p
running through P in index order and, for each p, s = 0,1,2.

An aux-free pattern encoding in the style of wClauses (one clause per pair of
shift-patterns with a smaller pattern on the later orbit) is about 9.5e6
clauses per consecutive pair, around 1.7e9 literals across a case. That does
not fit in the 31 GiB host under the 6-solver cap. The clauses below are the
linear Tseitin encoding of the same 36-bit order. Each auxiliary index is
absent from the input CNF, is not an S/d literal, and is at most the header
variable count. On the S variables the extension is equisatisfiable with the
order rule.

Usage:
    python3 scripts/t6_cov_sbp.py self-test
    python3 scripts/t6_cov_sbp.py check CNF N
    python3 scripts/t6_cov_sbp.py augment CNF N DST
"""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path


def neg3(s: int) -> int:
    """Fin 3 negation. Not a raw integer subtraction."""
    return (0, 2, 1)[s]


def xvar(i: int, j: int, s: int) -> int:
    return 1 + 3 * (i * 33 + j) + s


def dvar(i: int) -> int:
    return 3169 + i


def lit_of(i: int, j: int, s: int) -> int:
    """Positive DIMACS variable of S(i, j, s), or 0 for the false diagonal."""
    if i == j:
        return 0 if s == 0 else dvar(i)
    if i < j:
        return xvar(i, j, s)
    return xvar(j, i, neg3(s))


def p_orbits(n: int) -> list[int]:
    """P(n) = [1, n] U [6, 17-n], increasing."""
    if not 0 <= n <= 5:
        raise ValueError(f"n out of range: {n}")
    return sorted(set(range(1, n + 1)) | set(range(6, 18 - n)))


def w_orbits(n: int) -> list[int]:
    """W(n) = [n+1, 5]."""
    if not 0 <= n <= 5:
        raise ValueError(f"n out of range: {n}")
    return list(range(n + 1, 6))


def f_orbits(n: int) -> list[int]:
    """F(n) = [18-n, 32]."""
    if not 0 <= n <= 5:
        raise ValueError(f"n out of range: {n}")
    return list(range(18 - n, 33))


def cov_orbits(n: int) -> list[int]:
    return w_orbits(n) + f_orbits(n)


def profile_lits(n: int, j: int) -> list[int]:
    """36 bits S(p, j, s): p over P(n) in index order, s = 0, 1, 2."""
    return [lit_of(p, j, s) for p in p_orbits(n) for s in (0, 1, 2)]


def consecutive_pairs(n: int) -> list[tuple[int, int]]:
    """Adjacent orbits inside W, then adjacent orbits inside F."""
    pairs: list[tuple[int, int]] = []
    for block in (w_orbits(n), f_orbits(n)):
        pairs.extend(zip(block, block[1:]))
    return pairs


def gauge_clauses(n: int) -> list[list[int]]:
    """Gauge clauses. No auxiliary variables. Literal 0 is never emitted."""
    clauses: list[list[int]] = []
    p_list = p_orbits(n)
    for j in cov_orbits(n):
        for pi, p in enumerate(p_list):
            for s in (1, 2):
                clause = [-lit_of(p, j, s), lit_of(p, j, 0)]
                for p2 in p_list[:pi]:
                    for s2 in (0, 1, 2):
                        clause.append(lit_of(p2, j, s2))
                clause = [lit for lit in clause if lit != 0]
                if any(lit == 0 for lit in clause):
                    raise RuntimeError("gauge emitted literal 0")
                clauses.append(clause)
    return clauses


class _Aux:
    def __init__(self, ids: list[int]) -> None:
        self.ids = ids
        self.i = 0

    def next(self) -> int:
        if self.i >= len(self.ids):
            raise RuntimeError("auxiliary pool exhausted")
        v = self.ids[self.i]
        self.i += 1
        return v


def lex_le_clauses(a_lits: list[int], b_lits: list[int], aux: _Aux) -> list[list[int]]:
    """Tseitin clauses for the bit-string a <=_lex b.

    e_0 is the constant true. e_{k+1} stands for "a and b agree on bits 0..k".
    For each k the order clause is (~e_k \\/ ~a[k] \\/ b[k]).
    """
    if len(a_lits) != 36 or len(b_lits) != 36:
        raise ValueError("profile width is 36")
    clauses: list[list[int]] = []
    e_prev: int | None = None
    for k in range(36):
        a = a_lits[k]
        b = b_lits[k]
        if a == 0 or b == 0:
            raise RuntimeError("profile literal is 0")
        if e_prev is None:
            clauses.append([-a, b])
        else:
            clauses.append([-e_prev, -a, b])
        if k == 35:
            break
        e = aux.next()
        if e_prev is None:
            clauses.append([-e, -a, b])
            clauses.append([-e, -b, a])
            clauses.append([-a, -b, e])
            clauses.append([a, b, e])
        else:
            p = e_prev
            clauses.append([-e, p])
            clauses.append([-e, -a, b])
            clauses.append([-e, -b, a])
            clauses.append([-p, -a, -b, e])
            clauses.append([-p, a, b, e])
        e_prev = e
    return clauses


def order_clauses(n: int, aux_ids: list[int]) -> list[list[int]]:
    """Lex-order clauses on consecutive orbits inside W and inside F."""
    aux = _Aux(aux_ids)
    clauses: list[list[int]] = []
    for j, jp in consecutive_pairs(n):
        clauses.extend(lex_le_clauses(profile_lits(n, j), profile_lits(n, jp), aux))
    if aux.i != len(aux_ids):
        raise RuntimeError(f"aux pool used {aux.i} of {len(aux_ids)}")
    return clauses


def aux_count(n: int) -> int:
    """One chain variable e_1 .. e_35 per consecutive pair."""
    return len(consecutive_pairs(n)) * 35


def _reserved_s_vars() -> set[int]:
    reserved = {0}
    for i in range(33):
        for j in range(33):
            for s in range(3):
                reserved.add(lit_of(i, j, s))
    return reserved


_RESERVED_S = _reserved_s_vars()


def unused_variables(used: bytearray, nvars: int, k: int) -> list[int]:
    """Highest k indices in 1..nvars that the CNF does not mention and that
    are not S/d literals. The header variable count stays nvars."""
    out: list[int] = []
    v = nvars
    while v >= 1 and len(out) < k:
        if not used[v] and v not in _RESERVED_S:
            out.append(v)
        v -= 1
    if len(out) < k:
        raise RuntimeError(f"need {k} unused variables in 1..{nvars}, found {len(out)}")
    return out


def scan_cnf(path: Path) -> tuple[int, int, bytearray, set[int]]:
    """Return header nvars, counted clauses, used-variable flags, unit literals."""
    nvars = None
    header_clauses = None
    counted = 0
    units: set[int] = set()
    with path.open("rb") as fh:
        for raw in fh:
            line = raw.strip()
            if not line or line.startswith(b"c") or line.startswith(b"%"):
                continue
            if line.startswith(b"p"):
                parts = line.split()
                if len(parts) < 4 or parts[1] != b"cnf":
                    raise ValueError(f"bad header: {line!r}")
                nvars = int(parts[2])
                header_clauses = int(parts[3])
                continue
            counted += 1
            toks = line.split()
            if toks and toks[-1] == b"0":
                toks = toks[:-1]
            lits = [int(tok) for tok in toks]
            if len(lits) == 1:
                units.add(lits[0])
            if nvars is None:
                raise ValueError("clause before header")
    if nvars is None or header_clauses is None:
        raise ValueError(f"no header in {path}")
    if counted != header_clauses:
        raise ValueError(
            f"{path}: header declares {header_clauses} clauses, counted {counted}"
        )
    used = bytearray(nvars + 1)
    with path.open("rb") as fh:
        for raw in fh:
            line = raw.strip()
            if not line or line[:1] in (b"c", b"p", b"%"):
                continue
            toks = line.split()
            if toks and toks[-1] == b"0":
                toks = toks[:-1]
            for tok in toks:
                v = abs(int(tok))
                if v > nvars:
                    raise ValueError(f"{path}: literal {tok!r} exceeds header {nvars}")
                if v:
                    used[v] = 1
    return nvars, counted, used, units


def check_units(path: str | Path, n: int) -> dict:
    """S(0, j, 0) is a positive unit for j in P(n), and S(0, j, s) is a
    negative unit for j in Cov(n) and s in {0,1,2}."""
    path = Path(path)
    nvars, nclauses, _used, units = scan_cnf(path)
    pos = [(j, lit_of(0, j, 0)) for j in p_orbits(n)]
    neg = [(j, s, -lit_of(0, j, s)) for j in cov_orbits(n) for s in (0, 1, 2)]
    missing_pos = [(j, lit) for j, lit in pos if lit not in units or lit <= 0]
    missing_neg = [(j, s, lit) for j, s, lit in neg if lit not in units or lit >= 0]
    return {
        "ok": not missing_pos and not missing_neg,
        "path": str(path),
        "n": n,
        "nvars": nvars,
        "nclauses": nclauses,
        "pos": pos,
        "neg": neg,
        "missing_pos": missing_pos,
        "missing_neg": missing_neg,
    }


def format_check(report: dict) -> str:
    lines = [
        f"CHECK {report['path']} n={report['n']} ok={report['ok']} "
        f"pos={len(report['pos']) - len(report['missing_pos'])}/{len(report['pos'])} "
        f"neg={len(report['neg']) - len(report['missing_neg'])}/{len(report['neg'])} "
        f"header_vars={report['nvars']} header_clauses={report['nclauses']}"
    ]
    for j, lit in report["pos"]:
        flag = "MISSING" if (j, lit) in report["missing_pos"] else "unit"
        lines.append(f"  S(0,{j},0) = {lit} {flag}")
    for j, s, lit in report["neg"]:
        flag = "MISSING" if (j, s, lit) in report["missing_neg"] else "unit"
        lines.append(f"  S(0,{j},{s}) = {lit} {flag}")
    return "\n".join(lines)


def augment(src: str | Path, n: int, dst: str | Path) -> dict:
    """Append gauge and order clauses. Header variable count is unchanged."""
    src = Path(src)
    dst = Path(dst)
    if src.resolve() == dst.resolve():
        raise ValueError("refusing to overwrite the source CNF")
    nvars, nclauses, used, _units = scan_cnf(src)
    gauge = gauge_clauses(n)
    pairs = consecutive_pairs(n)
    aux_ids = unused_variables(used, nvars, aux_count(n))
    order = order_clauses(n, aux_ids)
    added = gauge + order
    for clause in added:
        if not clause or any(lit == 0 or abs(lit) > nvars for lit in clause):
            raise RuntimeError(f"illegal appended clause {clause}")
    gauge_vars = {abs(lit) for clause in gauge for lit in clause}
    if gauge_vars & set(aux_ids):
        raise RuntimeError("gauge clause uses an auxiliary variable")
    new_clauses = nclauses + len(added)
    with src.open("rb") as fin, dst.open("wb") as fout:
        replaced = False
        for raw in fin:
            if not replaced and raw.lstrip().startswith(b"p"):
                fout.write(f"p cnf {nvars} {new_clauses}\n".encode())
                replaced = True
                continue
            fout.write(raw)
        if not replaced:
            raise RuntimeError("header not written")
        for clause in added:
            fout.write((" ".join(str(lit) for lit in clause) + " 0\n").encode())
    out_vars, out_clauses, _used2, _units2 = scan_cnf(dst)
    if out_vars != nvars or out_clauses != new_clauses:
        raise RuntimeError(
            f"output header {out_vars} {out_clauses}, expected {nvars} {new_clauses}"
        )
    return {
        "nvars": nvars,
        "src_clauses": nclauses,
        "gauge_clauses": len(gauge),
        "order_clauses": len(order),
        "aux_variables": len(aux_ids),
        "dst_clauses": out_clauses,
        "pairs": len(pairs),
    }


def _clause_true(clause: list[int], assign: dict[int, bool]) -> bool:
    for lit in clause:
        val = assign[abs(lit)]
        if (lit > 0 and val) or (lit < 0 and not val):
            return True
    return False


def _propagate(clauses: list[list[int]], assign: dict[int, bool]) -> tuple[bool, dict[int, bool | None]]:
    """Unit propagation. Returns (no_conflict, assignment with None = free)."""
    state: dict[int, bool | None] = dict(assign)
    changed = True
    steps = 0
    while changed:
        changed = False
        steps += 1
        if steps > 100000:
            raise RuntimeError("propagation did not finish")
        for clause in clauses:
            sat = False
            free: int | None = None
            multi = False
            for lit in clause:
                val = state.get(abs(lit))
                if val is None:
                    if free is None:
                        free = lit
                    else:
                        multi = True
                    continue
                truth = val if lit > 0 else not val
                if truth:
                    sat = True
                    break
            if sat:
                continue
            if free is None:
                return False, state
            if not multi:
                state[abs(free)] = free > 0
                changed = True
    return True, state


def _bind_profile(n: int, orbit: int, bits: list[int], assign: dict[int, bool]) -> None:
    lits = profile_lits(n, orbit)
    if len(bits) != len(lits):
        raise ValueError("profile width")
    for lit, bit in zip(lits, bits):
        assign[lit] = bool(bit)


def _canonical_aux(bits_a: list[int], bits_b: list[int]) -> list[bool]:
    """e_1 .. e_35: e_{k+1} is true iff bits agree on 0..k."""
    agree = True
    out: list[bool] = []
    for k in range(35):
        agree = agree and (bool(bits_a[k]) == bool(bits_b[k]))
        out.append(agree)
    return out


def self_test() -> int:
    failures: list[str] = []

    def expect(cond: bool, msg: str) -> None:
        if not cond:
            failures.append(msg)

    expect(lit_of(0, 1, 0) == 4, f"S(0,1,0)={lit_of(0, 1, 0)}, expected 4")
    expect(lit_of(0, 2, 0) == 7, f"S(0,2,0)={lit_of(0, 2, 0)}, expected 7")
    expect(lit_of(0, 4, 0) == 13, f"S(0,4,0)={lit_of(0, 4, 0)}, expected 13")
    expect(lit_of(0, 4, 1) == 14, "S(0,4,1)")
    expect(lit_of(0, 4, 2) == 15, "S(0,4,2)")
    expect(dvar(0) == 3169, "dvar(0)")
    expect(lit_of(5, 5, 0) == 0, "diagonal s=0")
    expect(lit_of(5, 5, 1) == dvar(5) and lit_of(5, 5, 2) == dvar(5), "diagonal s>0")
    expect(neg3(0) == 0 and neg3(1) == 2 and neg3(2) == 1, "neg3")
    expect(lit_of(1, 0, 0) == lit_of(0, 1, 0), "sym s=0")
    expect(lit_of(1, 0, 1) == lit_of(0, 1, 2), "sym s=1 uses neg")
    expect(lit_of(1, 0, 2) == lit_of(0, 1, 1), "sym s=2 uses neg")

    for n in range(6):
        p_set = p_orbits(n)
        w_set = w_orbits(n)
        f_set = f_orbits(n)
        expect(len(p_set) == 12, f"n={n} |P|={len(p_set)}")
        expect(len(w_set) + len(f_set) == 20, f"n={n} |Cov|")
        expect(not (set(p_set) & set(w_set) or set(p_set) & set(f_set)), f"n={n} overlap")
        expect(p_set == sorted(p_set) and w_set == sorted(w_set), f"n={n} order")
        for j in w_set + f_set:
            lits = profile_lits(n, j)
            expect(len(lits) == len(set(lits)) == 36, f"n={n} j={j} profile collision")
            expect(all(lit > 0 for lit in lits), f"n={n} j={j} zero lit")

    expect(p_orbits(0) == list(range(6, 18)), "P(0)")
    expect(w_orbits(0) == [1, 2, 3, 4, 5], "W(0)")
    expect(f_orbits(0) == list(range(18, 33)), "F(0)")
    expect(w_orbits(5) == [], "W(5) empty")
    expect(f_orbits(5) == list(range(13, 33)), "F(5)")
    expect(len(consecutive_pairs(0)) == 18, "pairs n=0")
    expect(len(consecutive_pairs(5)) == 19, "pairs n=5")
    expect(consecutive_pairs(3)[0] == (4, 5), "first W pair n=3")

    n = 3
    j = 4
    p_list = p_orbits(n)
    g = gauge_clauses(n)
    expect(len(g) == 20 * 12 * 2, f"gauge count {len(g)}")
    expect(g[0] == [-lit_of(p_list[0], j, 1), lit_of(p_list[0], j, 0)], "first gauge")
    expect(g[1] == [-lit_of(p_list[0], j, 2), lit_of(p_list[0], j, 0)], "second gauge")
    p1 = p_list[1]
    expect(
        g[2]
        == [
            -lit_of(p1, j, 1),
            lit_of(p1, j, 0),
            lit_of(p_list[0], j, 0),
            lit_of(p_list[0], j, 1),
            lit_of(p_list[0], j, 2),
        ],
        "gauge with one earlier orbit",
    )
    expect(all(lit != 0 for clause in g for lit in clause), "gauge skips 0")

    def gauge_assign(edges: dict[tuple[int, int], bool]) -> dict[int, bool]:
        assign: dict[int, bool] = {}
        for clause in g:
            for lit in clause:
                assign.setdefault(abs(lit), False)
        for (p, s), bit in edges.items():
            assign[lit_of(p, j, s)] = bit
        return assign

    p0 = p_list[0]
    shift0 = gauge_assign({(p0, 0): True})
    expect(all(_clause_true(c, shift0) for c in g), "gauge shift-0 first edge satisfied")
    shift0_later = gauge_assign({(p_list[1], 0): True, (p_list[3], 1): True})
    expect(
        all(_clause_true(c, shift0_later) for c in g),
        "gauge first edge at later orbit, shift 0, satisfied",
    )
    shift1 = gauge_assign({(p0, 1): True})
    blocked = [c for c in g if not _clause_true(c, shift1)]
    expect(len(blocked) >= 1, "gauge shift-1-only first edge blocked")
    expect(
        [-lit_of(p0, j, 1), lit_of(p0, j, 0)] in blocked,
        "the shift-1 clause itself is the blocker",
    )

    aux_ids = list(range(100_000, 100_000 + 35))
    one_pair = lex_le_clauses(profile_lits(n, 4), profile_lits(n, 5), _Aux(aux_ids))
    expect(len(one_pair) == 210, f"lex clauses {len(one_pair)}")
    expect(
        one_pair[0] == [-lit_of(p0, 4, 0), lit_of(p0, 5, 0)],
        "first order clause is the leading bits",
    )

    def order_model(bits_lo: list[int], bits_hi: list[int], flip: bool) -> tuple[bool, bool]:
        """Return (canonical assignment satisfies, propagation has no conflict)."""
        bits_j = bits_hi if flip else bits_lo
        bits_jp = bits_lo if flip else bits_hi
        assign: dict[int, bool] = {}
        _bind_profile(n, 4, bits_j, assign)
        _bind_profile(n, 5, bits_jp, assign)
        for var, bit in zip(aux_ids, _canonical_aux(bits_j, bits_jp)):
            assign[var] = bit
        canonical_ok = all(_clause_true(c, assign) for c in one_pair)
        seed = {v: val for v, val in assign.items() if v < 100_000}
        ok_prop, _state = _propagate(one_pair, seed)
        return canonical_ok, ok_prop

    zeros = [0] * 36
    ones = [1] * 36
    lo_at_0 = [0] + [1] * 35
    hi_at_0 = [1] + [0] * 35
    lo_at_7 = [1] * 7 + [0] + [1] * 28
    hi_at_7 = [1] * 7 + [1] + [0] * 28

    for name, lo, hi in (
        ("equal-zero", zeros, zeros),
        ("equal-one", ones, ones),
        ("less-at-0", lo_at_0, hi_at_0),
        ("less-at-7", lo_at_7, hi_at_7),
    ):
        sat, prop = order_model(lo, hi, flip=False)
        expect(sat and prop, f"order in-order {name}: satisfied={sat} prop={prop}")
        sat_r, prop_r = order_model(lo, hi, flip=True)
        if name.startswith("equal"):
            expect(sat_r and prop_r, f"order equal reverse {name}")
        else:
            expect((not sat_r) and (not prop_r), f"order reversed {name}: blocked sat={sat_r} prop={prop_r}")

    full_aux = list(range(200_000, 200_000 + aux_count(5)))
    full = order_clauses(5, full_aux)
    expect(len(full) == 19 * 210, f"n=5 order clauses {len(full)}")
    expect(len(gauge_clauses(5)) == 480, "n=5 gauge")

    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "in.cnf"
        dst = Path(tmp) / "out.cnf"
        src.write_text("c synthetic\np cnf 100000 2\n1 0\n-2 0\n", encoding="utf-8")
        stats = augment(src, 4, dst)
        text = dst.read_text(encoding="utf-8").splitlines()
        expect(text[0] == "c synthetic", "comment preserved")
        expect(text[1] == f"p cnf 100000 {2 + stats['gauge_clauses'] + stats['order_clauses']}", "header")
        expect(text[2] == "1 0" and text[3] == "-2 0", "original clauses preserved")
        expect(stats["nvars"] == 100000, "nvars returned")
        expect(stats["gauge_clauses"] == 480 and stats["order_clauses"] == 18 * 210, "synthetic counts")
        for line in text[4:]:
            for tok in line.split()[:-1]:
                lit = int(tok)
                expect(lit != 0 and abs(lit) <= 100000, f"synthetic lit {lit}")

    if failures:
        for msg in failures:
            print(f"FAIL {msg}")
        print(f"SELF-TEST FAIL {len(failures)}")
        return 1
    print("SELF-TEST PASS")
    print("gauge shift-0 profile: satisfied")
    print("gauge shift-1-only profile: blocked")
    print("order in-order pair: satisfied")
    print("order reversed pair: blocked")
    print("header variable count preserved on synthetic CNF")
    return 0


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__)
        return 2
    cmd = argv[1]
    if cmd == "self-test":
        return self_test()
    if cmd == "check":
        if len(argv) != 4:
            print("usage: t6_cov_sbp.py check CNF N", file=sys.stderr)
            return 2
        report = check_units(argv[2], int(argv[3]))
        print(format_check(report))
        return 0 if report["ok"] else 1
    if cmd == "augment":
        if len(argv) != 5:
            print("usage: t6_cov_sbp.py augment CNF N DST", file=sys.stderr)
            return 2
        stats = augment(argv[2], int(argv[3]), argv[4])
        print(
            f"AUGMENT n={argv[3]} vars={stats['nvars']} "
            f"clauses={stats['src_clauses']}+{stats['gauge_clauses']}+{stats['order_clauses']} "
            f"={stats['dst_clauses']} aux={stats['aux_variables']} pairs={stats['pairs']}"
        )
        return 0
    print(f"unknown command {cmd}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
