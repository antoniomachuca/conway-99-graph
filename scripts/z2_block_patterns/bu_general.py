"""Block-union sums for |T| = tau in {1, ..., 5} (note 25, lead 1).  EXPLORED (screen).

Anchor p = 2i, T a union of blocks of p (line_law.blocks_at), P_T its 2 tau points, W the far
vertices avoiding edge i, khat(v) = |Phi_p(v) & P_T|, m(v) = #{s in T : 2s in v},
e_T(v) = |v & P_T|.  With m_g matching edges (k = 2 m_g) the k-general sums are

  BU0(tau)  sum_v khat(v)          = 2 tau (2 m_g - 4)
  BU1(tau)  sum_v [khat(v) = 2]    = C(2 tau, 2) - tau = 2 tau (tau - 1)
  BU2(tau)  sum_v khat(v) m(v)     = 4 tau (tau - 1)
  S(tau)    sum_o f(o)             = (m_g - 1)(m_g - 2) - C(tau, 2) + 6 tau (tau - 1)

with f(o) = [o not in E_T] + sum_{u in o} ([khat(u) = 2] + khat(u) m(u)) as in note 23 section 3
(E_T = the C(tau, 2) orbits over edge-pairs inside T with same-parity points).  The union law
(k = 14) is e_T(v) + khat(v) + khat(tv) = tau; at k = 22 it must fail somewhere.

The script also tallies, per tau, the orbit classes (e_T, khat(v), khat(tv), parity of f) on the
orbits where the law holds, to show where the parity of f(o) is not forced.

Run:  python3 -I bu_general.py CACHE [LIMIT_PER_GRAPH]   (env CAP: unions per (anchor, tau), default 12;
      GRAPHS=BvLS,... restricts the graphs; SKIP=n skips the first n involutions of each graph)
"""
import os
import pickle
import sys
from collections import Counter, defaultdict
from itertools import combinations
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "z2_kempty_vertex"))
import line_law as ll  # noqa: E402


CAP = int(os.environ.get("CAP", "12"))   # unions per (anchor, tau)
GRAPHS = set(filter(None, os.environ.get("GRAPHS", "").split(",")))   # only these graphs
SKIP = int(os.environ.get("SKIP", "0"))   # skip the first SKIP involutions of each graph


def main():
    D = pickle.load(open(sys.argv[1], "rb"))
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9
    per = Counter()
    cases = Counter()
    fails = Counter()
    law_ok = Counter()
    law_bad = Counter()
    odd_on_law = defaultdict(Counter)
    seen = Counter()
    for e in D:
        if GRAPHS and e["graph"] not in GRAPHS:
            continue
        seen[e["graph"]] += 1
        if seen[e["graph"]] <= SKIP or per[e["graph"]] >= limit:
            continue
        per[e["graph"]] += 1
        adj, t, k = ll.build_graph(e)
        mg, NE = e["m"], e["NE"]
        off = 1 + k
        far = {frozenset(xy): off + v for v, xy in enumerate(NE)}
        for i in range(mg):
            B = ll.blocks_at(e["mu"], e["nu"], mg, i)
            Ts = set()
            for r in range(1, len(B)):
                for sel in combinations(B, r):
                    Ts.add(tuple(sorted(j for b in sel for j in b)))
            if not Ts:
                continue
            p = 2 * i
            W = [off + v for v, (x, y) in enumerate(NE) if x // 2 != i and y // 2 != i]
            phi = {w: {z for z in range(k) if z // 2 != i and far[frozenset((p, z))] in adj[w]}
                   for w in W}
            pts = {w: set(NE[w - off]) for w in W}
            seen_tau = Counter()
            for T in sorted(Ts):
                tau = len(T)
                if tau > 5 or seen_tau[tau] >= CAP:
                    continue
                seen_tau[tau] += 1
                g = e["graph"]
                cases[(g, tau)] += 1
                PT = {z for j in T for z in (2 * j, 2 * j + 1)}
                kh = {w: len(phi[w] & PT) for w in W}
                mm = {w: sum(1 for z in pts[w] if z in PT and z % 2 == 0) for w in W}
                if sum(kh.values()) != 2 * tau * (2 * mg - 4):
                    fails[(g, tau, "BU0")] += 1
                if sum(kh[w] == 2 for w in W) != 2 * tau * (tau - 1):
                    fails[(g, tau, "BU1")] += 1
                if sum(kh[w] * mm[w] for w in W) != 4 * tau * (tau - 1):
                    fails[(g, tau, "BU2")] += 1
                S = 0
                for w in W:
                    tw = t[w]
                    if tw < w:
                        continue
                    eT = len(pts[w] & PT)
                    e3 = eT == 2 and mm[w] in (0, 2)
                    f = (not e3) + sum((kh[u] == 2) + kh[u] * mm[u] for u in (w, tw))
                    S += f
                    if eT + kh[w] + kh[tw] == tau:
                        law_ok[(g, tau)] += 1
                        u0, u1 = (w, tw) if mm[w] >= mm[tw] else (tw, w)
                        odd_on_law[tau][(eT, int(e3), kh[u0], kh[u1], f & 1)] += 1
                    else:
                        law_bad[(g, tau)] += 1
                want = (mg - 1) * (mg - 2) - comb(tau, 2) + 6 * tau * (tau - 1)
                if S != want:
                    fails[(g, tau, "S")] += 1
    for g in per:
        line = [f"{g}: involutions={per[g]}"]
        for tau in range(1, 6):
            if cases[(g, tau)]:
                line.append(f"tau={tau}: cases {cases[(g, tau)]}, orbits law-ok {law_ok[(g, tau)]} "
                            f"law-violating {law_bad[(g, tau)]}")
        print("; ".join(line))
    for tau in sorted(odd_on_law):
        print(f"tau={tau} orbit classes on law-ok orbits (e_T, inE, khat(u0), khat(u1), f mod 2): "
              f"{dict(sorted(odd_on_law[tau].items()))}")
    print("failures:", dict(sorted(fails.items())) if fails else "none")


if __name__ == "__main__":
    main()
