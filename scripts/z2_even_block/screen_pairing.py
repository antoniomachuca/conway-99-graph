"""Lead C screen (prompt 31 section 3 C): candidate pairings of the non-K edges at an anchor.
EXPLORED tool.

  python3 -I screen_pairing.py Q0_CTL.pkl

For every control involution and every anchor e (p = 2e), on the points Y off E_e:
  * labels K/A/B/Z of the other edges and the block sizes (orbits of <mu_p, nu_p, tau>);
  * Fix = Fix(mu_p nu_p), f_e = (|Fix| - 2 kappa_e)/2, whether Fix is tau-closed;
  * whether mu_p, nu_p commute with tau on Y (then they induce involutions on edges, whose fixed
    edges are the edges on which the map is twin);
  * the candidate pairings iota_mu, iota_nu (edge maps of mu_p, nu_p when they commute with tau):
    is iota fixed-point-free exactly off K_e?
  * N_W = #{t-orbits {w, tw} of W : Phi_p(w) and Phi_p(tw) meet}, against 2(m - 1) - |Fix|
    (partner orbits of the orbits through e that leave E_e, note 36 section 3.3 item 4).
"""
import pickle
import sys
from collections import Counter


def blocks(m, e, mu, nu):
    Y = [z for z in range(2 * m) if z // 2 != e]
    parent = {s: s for s in range(m) if s != e}

    def find(s):
        while parent[s] != s:
            parent[s] = parent[parent[s]]
            s = parent[s]
        return s

    for z in Y:
        for h in (mu, nu):
            a, b = find(z // 2), find(h[z] // 2)
            if a != b:
                parent[a] = b
    out = {}
    for s in parent:
        out.setdefault(find(s), []).append(s)
    return sorted(len(b) for b in out.values())


def main():
    C = pickle.load(open(sys.argv[1], "rb"))
    stats = Counter()
    per_graph = {}
    for c in C:
        m, g = c["m"], c["graph"]
        K = {tuple(sorted(p)) for p in c["K"]}
        idx, phi = c["idx"], c["phi"]
        G = per_graph.setdefault(g, Counter())
        for e in range(m):
            p = 2 * e
            mu, nu = c["mu"][p], c["nu"][p]
            Y = [z for z in range(2 * m) if z // 2 != e]
            Ke = {s for s in range(m) if s != e and tuple(sorted((e, s))) in K}
            lab = {}
            for s in range(m):
                if s == e:
                    continue
                a, b = mu[2 * s] == 2 * s + 1, nu[2 * s] == 2 * s + 1
                lab[s] = "K" if a and b else "A" if a else "B" if b else "Z"
            assert {s for s in lab if lab[s] == "K"} == Ke, "BL2 label check"
            fix = {x for x in Y if mu[nu[x]] == x}
            kap = len(Ke)
            f_e = (len(fix) - 2 * kap) // 2
            G["anchors"] += 1
            G[f"labels {''.join(sorted(lab.values()))}"] += 1
            G[f"blocks {tuple(blocks(m, e, mu, nu))}"] += 1
            G[f"f_e={f_e}"] += 1
            G[f"Fix tau-closed={all((x ^ 1) in fix for x in fix)}"] += 1
            cm = all(mu[x ^ 1] == mu[x] ^ 1 for x in Y)
            cn = all(nu[x ^ 1] == nu[x] ^ 1 for x in Y)
            G[f"mu commutes with tau={cm}"] += 1
            G[f"nu commutes with tau={cn}"] += 1
            for name, h, ok in (("mu", mu, cm), ("nu", nu, cn)):
                if not ok:
                    continue
                iota = {s: h[2 * s] // 2 for s in lab}
                fixed = {s for s in lab if iota[s] == s}
                G[f"iota_{name} fixed edges == K_e: {fixed == Ke}"] += 1
            nw = 0
            for x in Y:
                for y in Y:
                    if x < y and x // 2 != y // 2 and x % 2 == 0:
                        v = (x, y)
                        tv = tuple(sorted((x ^ 1, y ^ 1)))
                        if set(phi[p][idx[v]]) & set(phi[p][idx[tv]]):
                            nw += 1
            G[f"N_W == 2(m-1) - |Fix|: {nw == 2 * (m - 1) - len(fix)}"] += 1
            G[f"N_W mod 4 = {nw % 4}"] += 1
            stats["anchors"] += 1
    for g, G in per_graph.items():
        print(f"== {g}")
        for k in sorted(G):
            print(f"   {k}: {G[k]}")
    print(dict(stats))


if __name__ == "__main__":
    main()
