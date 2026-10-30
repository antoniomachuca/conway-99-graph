"""Map the clauses of a drat-trim core of a v1 K-type CNF (`cnfZ2K r`) back to their families.

Read-only.  Usage (through run_child.py):
    python3 -I core_forensics.py LAYOUT_DIR EXPORT_DIR CORE r

LAYOUT_DIR holds specs.txt and far.txt (dumped from Lean by DumpSpecs.lean / DumpFar.lean,
~/conway_scratch/sparse_math_20261030).  EXPORT_DIR holds Z2K_base.cnf, cut_tail.cnf and
Z2K_rNN_units.cnf of note 30.  CORE is a DIMACS core (.cnf or .cnf.zst).
"""
import collections
import json
import subprocess
import sys


def read_clauses(path):
    if path.endswith(".zst"):
        data = subprocess.run(["zstd", "-dc", path], check=True, capture_output=True).stdout.decode()
    else:
        with open(path) as f:
            data = f.read()
    out = []
    for line in data.splitlines():
        if not line or line[0] in "pc":
            continue
        lits = [int(t) for t in line.split()]
        assert lits[-1] == 0
        out.append(tuple(sorted(lits[:-1])))
    return out


def load_layout(d):
    specs = []
    with open(d + "/specs.txt") as f:
        head = f.readline().split()
        n_and, n_flip, n_unit = int(head[1]), int(head[3]), int(head[5])
        for line in f:
            t = line.split()
            if t[0] == "deg":
                kind, par, rest = "deg", (int(t[1]),), t[2:]
            else:
                kind, par, rest = t[0], (int(t[1]), int(t[2])), t[3:]
            base, b, ln, ncl = map(int, rest)
            specs.append((kind, par, b, ln, ncl))
    far = {}
    pair_e = {}
    with open(d + "/far.txt") as f:
        for line in f:
            t = line.replace("[", " ").replace("]", " ").replace(",", " ").split()
            if t[0] == "far":
                far[int(t[1])] = (int(t[3]), int(t[4]))
            elif t[0] == "pair":
                pair_e[int(t[1])] = (int(t[3]), int(t[4]))
    return n_and, n_flip, n_unit, specs, far, pair_e


def base_labels(n_and, n_flip, n_unit, specs):
    lab = []
    # andClauses: pairs × 84 × 3, pairs in the order of the k specs
    kpairs = [s[1] for s in specs if s[0] == "k"]
    for (i, j) in kpairs:
        for k in range(84):
            lab += [("and", (i, j))] * 3
    assert len(lab) == n_and
    lab += [("flip", ())] * n_flip
    lab += [("unit", ())] * n_unit
    for (kind, par, b, ln, ncl) in specs:
        lab += [(kind, par)] * ncl
    return lab


def cut_label(i):
    if i < 140:
        return "cut.P'"
    if i < 3080:
        return "cut.S1"
    if i < 3150:
        return "cut.BU3"
    if i < 6510:
        return "cut.BL2f"
    return "cut.BL2r"


def main():
    lay, exp, core_path, r = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    n_and, n_flip, n_unit, specs, far, pair_e = load_layout(lay)
    lab = base_labels(n_and, n_flip, n_unit, specs)
    index = {}
    for i, cl in enumerate(read_clauses(exp + "/Z2K_base.cnf")):
        index.setdefault(cl, ("base", i))
    assert len(lab) == i + 1, (len(lab), i + 1)
    for i, cl in enumerate(read_clauses(exp + "/cut_tail.cnf")):
        index.setdefault(cl, ("cut", i))
    for i, cl in enumerate(read_clauses(exp + "/Z2K_r%02d_units.cnf" % r)):
        index.setdefault(cl, ("kunit", i))
    core = read_clauses(core_path)
    hist = collections.Counter()
    specs_used = collections.defaultdict(set)
    kunits = []
    miss = 0
    far_touch = collections.Counter()
    for cl in core:
        src = index.get(cl)
        if src is None:
            miss += 1
            continue
        if src[0] == "base":
            kind, par = lab[src[1]]
            hist[kind] += 1
            specs_used[kind].add(par)
        elif src[0] == "cut":
            hist[cut_label(src[1])] += 1
            specs_used[cut_label(src[1])].add(src[1])
        else:
            hist["kunit"] += 1
            kunits.append(list(cl))
        for l in cl:
            v = abs(l)
            if v < 7057:
                y, z = divmod(v - 1, 84)
                far_touch[y] += 1
                far_touch[z] += 1
    res = {
        "r": r, "core": len(core), "unmatched": miss, "hist": dict(hist),
        "distinct": {k: len(v) for k, v in specs_used.items()},
        "kunits": kunits,
        "deg_specs": sorted(p[0] for p in specs_used["deg"]),
        "nf_specs_count_by_point": dict(collections.Counter(p[0] for p in specs_used["nf"])),
        "k_specs_by_b": dict(collections.Counter(
            next(s[2] for s in specs if s[0] == "k" and s[1] == p) for p in specs_used["k"])),
        "far_touched": len(far_touch),
        "far_touch_min": min(far_touch.values()) if far_touch else 0,
    }
    print(json.dumps(res))


if __name__ == "__main__":
    main()
