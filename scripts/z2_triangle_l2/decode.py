"""Decode a Kissat model of a TriangleEnc CNF: link data, blocks of the 18 lines at D, fix(mu).

Usage: decode.py <cnf.json> <kissat log with v-lines>
Blocks: connected components of the support of M_AB, M_AC, M_BC on the 6+6+6 tau-edges
(note 23-29 block structure); a block with s = 1 is a grid.
"""
import json
import sys


def main():
    meta = json.load(open(sys.argv[1]))
    val = {}
    for line in open(sys.argv[2]):
        if line.startswith("v "):
            for t in line.split()[1:]:
                x = int(t)
                if x:
                    val[abs(x)] = x > 0
    Z = meta["k"] - 2
    free = {tuple(k.split("|")): v for k, v in meta["free"].items()}

    def get(t, i, j):
        return val[free[(t, str(i), str(j))]]

    tB = {y: [x for x in range(Z) if x != y and get("TB", min(x, y), max(x, y))] for y in range(Z)}
    tC = {y: [x for x in range(Z) if x != y and get("TC", min(x, y), max(x, y))] for y in range(Z)}
    sig = {y: [x for x in range(Z) if get("S", y, x)] for y in range(Z)}
    assert all(len(v) == 1 for v in list(tB.values()) + list(tC.values()) + list(sig.values()))
    tB = {y: v[0] for y, v in tB.items()}
    tC = {y: v[0] for y, v in tC.items()}
    sig = {y: v[0] for y, v in sig.items()}
    tA = {z: z ^ 1 for z in range(Z)}
    # tau-edges as frozensets, points carried by f_AB = f_AC = id (labels), sigma for B->C
    EA = sorted({frozenset((z, tA[z])) for z in range(Z)}, key=min)
    EB = sorted({frozenset((z, tB[z])) for z in range(Z)}, key=min)
    EC = sorted({frozenset((z, tC[z])) for z in range(Z)}, key=min)
    nodes = [("A", e) for e in EA] + [("B", e) for e in EB] + [("C", e) for e in EC]
    idx = {n: i for i, n in enumerate(nodes)}
    par = list(range(len(nodes)))

    def find(i):
        while par[i] != i:
            par[i] = par[par[i]]
            i = par[i]
        return i

    def union(i, j):
        par[find(i)] = find(j)

    for ea in EA:
        for eb in EB:
            if ea & eb:
                union(idx[("A", ea)], idx[("B", eb)])
        for ec in EC:
            if ea & ec:
                union(idx[("A", ea)], idx[("C", ec)])
    for eb in EB:
        img = frozenset(sig[y] for y in eb)
        for ec in EC:
            if img & ec:
                union(idx[("B", eb)], idx[("C", ec)])
    comps = {}
    for n in nodes:
        comps.setdefault(find(idx[n]), []).append(n)
    sizes = sorted(len(c) // 3 for c in comps.values())
    mu_fix = sum(1 for z in range(Z) if sig[z] == z)
    print(json.dumps({"tauB": tB, "tauC": tC, "sigma": sig, "block_s": sizes, "fix_mu": mu_fix,
                      "r_AB": len(set(EA) & set(EB)), "r_AC": len(set(EA) & set(EC)),
                      "r_BC": sum(1 for eb in EB if frozenset(sig[y] for y in eb) in set(EC))}))


if __name__ == "__main__":
    main()
