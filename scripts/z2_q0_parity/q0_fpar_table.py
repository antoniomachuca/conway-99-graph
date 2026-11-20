"""Parity of the Theorem P orbit term f(o) at an edge of K-degree 2.  EXPLORED.

  python3 -I q0_fpar_table.py

Anchor point 0, T = (1, 2, 3); edges 1, 2 carry kind-2 edge-pairs {0,1}, {0,2} (one letter each,
S1), edge 3 does not.  Enumerates every orbit pattern (base of v, letters at edges 1 and 2,
the points of Phi(v) and Psi(v) in E_3) and tabulates f(o) mod 2 against
c_3 = [3 in base v] + [3 in base Phi(v)] + [3 in base Psi(v)] and r_3 = [3 in base v] + N_3(v).
Used in docs/hz2_paths/14_q0_kind2_saturation.md section 5.
"""
import itertools
from collections import Counter, defaultdict
tw = lambda z: z ^ 1
T = (1, 2, 3)
Y = list(range(2, 14))
W = [frozenset(p) for p in itertools.combinations(Y, 2) if p[0] // 2 != p[1] // 2]
ORB = [v for v in W if min(v) % 2 == 0]
PT = [z for s in T for z in (2 * s, 2 * s + 1)]
E3sets = [frozenset(c) for r in range(3) for c in itertools.combinations((6, 7), r)]
table = defaultdict(Counter)
for v in ORB:
    tv = frozenset(map(tw, v))
    bv = {z // 2 for z in v}
    same = (min(v) % 2) == (max(v) % 2)
    inE3orb = (len(bv & set(T)) == 2) and same
    # letters on edges 1, 2: for s not in base(v), one point of E_s goes to Phi(v) or Psi(v)
    opts = []
    for s in (1, 2):
        if s in bv:
            opts.append([(frozenset(), frozenset())])
        else:
            opts.append([(frozenset([z]), frozenset()) for z in (2 * s, 2 * s + 1)] +
                        [(frozenset(), frozenset([z])) for z in (2 * s, 2 * s + 1)])
    for (a1, b1), (a2, b2) in itertools.product(*opts):
        for A3 in E3sets:
            for B3 in E3sets:
                A = a1 | a2 | A3          # Phi(v) & P_T
                B = b1 | b2 | B3          # Psi(v) & P_T
                if len(A) > 2 or len(B) > 2:
                    continue
                k = len({z // 2 for z in A})
                kp = len({z // 2 for z in B})
                m = sum(1 for s in T if 2 * s in v)
                mp = sum(1 for s in T if 2 * s in tv)
                f = int(not inE3orb) + int(k == 2) + k * m + int(kp == 2) + kp * mp
                c3 = int(3 in bv) + int(bool(A3)) + int(bool(B3))
                r3 = int(3 in bv) + len(A3) + len(B3)
                key = (c3, r3, int(3 in bv), len(A3), len(B3))
                table[key][f % 2] += 1
for key in sorted(table):
    print("c3,r3,own3,|A3|,|B3| =", key, "f mod 2 counts", dict(table[key]))
