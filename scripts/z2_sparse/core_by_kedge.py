"""Second pass of core_forensics.py: per K-edge use of the S1 / BL2f cuts, and the bases of the
far-vertex pairs whose lambda/mu counters (k specs) appear in the core.  Read-only.
Usage: python3 -I core_by_kedge.py LAYOUT_DIR EXPORT_DIR CORE r
"""
import collections
import sys

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import core_forensics as cf  # noqa: E402

KSETS = {10: [0, 6, 11, 15], 18: [0, 6, 11, 15, 18], 19: [0, 6, 11, 15, 20]}
E = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
     (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]


def main():
    lay, exp, core_path, r = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    n_and, n_flip, n_unit, specs, far, pair_e = cf.load_layout(lay)
    lab = cf.base_labels(n_and, n_flip, n_unit, specs)
    base_of = {y: tuple(sorted((p[0] // 2, p[1] // 2))) for y, p in far.items()}
    K = {E[c] for c in KSETS[r]}
    kverts = {v for e in K for v in e}
    xv = {}
    for y in range(84):
        for z in range(y, 84):
            xv[1 + y * 84 + z] = (y, z)
    index = {}
    for i, cl in enumerate(cf.read_clauses(exp + "/Z2K_base.cnf")):
        index.setdefault(cl, ("base", i))
    for i, cl in enumerate(cf.read_clauses(exp + "/cut_tail.cnf")):
        index.setdefault(cl, ("cut", i))
    kalit = {}
    for c, (i, j) in enumerate(E):
        pass
    core = cf.read_clauses(core_path)
    s1_by_c = collections.Counter()
    bl2_by_c = collections.Counter()
    kspec_cls = collections.Counter()
    kspec_all = collections.Counter()
    nf_cls = collections.Counter()
    nf_all = collections.Counter()
    seen_k, seen_nf = set(), set()

    def edge_of_ka(cl):
        # the negative literals -ka c, -kb c: decode c from the far pair of the smallest
        for l in cl:
            if l < 0 and -l in xv:
                y, z = xv[-l]
                b1, b2 = base_of[y], base_of[z]
                if b1 == b2 and b1 in [E[c] for c in range(21)]:
                    return b1
        return None

    def kcls(pair):
        b1, b2 = base_of[pair[0]], base_of[pair[1]]
        return (int(b1 in K) + int(b2 in K), int(b1 == b2))

    for (kind, par, b, ln, ncl) in specs:
        if kind == "k":
            kspec_all[(kcls(par), b)] += 1
        elif kind == "nf":
            nf_all[(int(par[0] // 2 in kverts), int(base_of[par[1]] in K))] += 1
    for cl in core:
        src = index.get(cl)
        if src is None:
            continue
        if src[0] == "cut":
            i = src[1]
            if 140 <= i < 3080:
                s1_by_c[edge_of_ka(cl)] += 1
            elif 3150 <= i < 6510:
                bl2_by_c[edge_of_ka(cl)] += 1
        elif src[0] == "base":
            kind, par = lab[src[1]]
            if kind == "k" and par not in seen_k:
                seen_k.add(par)
                b = next(s[2] for s in specs if s[0] == "k" and s[1] == par)
                kspec_cls[(kcls(par), b)] += 1
            if kind == "nf" and par not in seen_nf:
                seen_nf.add(par)
                nf_cls[(int(par[0] // 2 in kverts), int(base_of[par[1]] in K))] += 1
    print("r", r, "K", sorted(K))
    print("S1 clauses per K-edge", dict(s1_by_c))
    print("BL2f clauses per K-edge", dict(bl2_by_c))
    print("k specs used / all, key ((#bases in K, same base), b):")
    for key in sorted(kspec_all):
        print("  ", key, kspec_cls[key], "/", kspec_all[key])
    print("nf specs used / all, key (point edge in V(K), base of j in K):")
    for key in sorted(nf_all):
        print("  ", key, nf_cls[key], "/", nf_all[key])


if __name__ == "__main__":
    main()
