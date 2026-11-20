"""Prompt 47, lead 3, C-L3 on the controls (EXPLORED, 2026-11-06; reads H2/H3 output only).

  python3 -I -B c_l3_eval.py

C-L3 (S/candidates.md): (I_pq + I_pq')/2 ≡ n_e(P_T) (mod 2) at every K base.
I_c is read twice:
  method 1: number of t-invariant cycles of the 2-regular bipartite graph between V_c and its
            antipodal cell (H3 field pairs[ANTI][3][0]);
  method 2: number of odd components of the quotient Q_c on P_T (H3 field Q[c][1]; the H3
            multigraph has each quotient edge twice, which leaves its components unchanged).
n_e is read twice: from the H3 record and from the H2 record of the same (graph, index, e, f).
Every disagreement is printed and counted.
"""
import glob
import json
from collections import Counter

S = "/Users/antoniomachuca/conway_scratch/letter_matchings_p47"
h2 = {}
for fn in glob.glob(S + "/h2/pieces/*.jsonl"):
    for L in open(fn):
        r = json.loads(L)
        h2[(r["graph"], r["gi"], r["e"], r["f"])] = r["n_e"]
cnt, dis_I, dis_n, miss, total = Counter(), 0, 0, 0, 0
for L in open(S + "/h3/h3_two_regular.jsonl"):
    r = json.loads(L)
    A = r["A"]
    e, f = (int(v) for v in r["ef"].split(","))
    total += 1
    I1 = (A["pairs"]["Vpq-Vppqq"][3][0], A["pairs"]["Vpqq-Vppq"][3][0])
    I2 = (A["Q"]["Vpq"][1], A["Q"]["Vpqq"][1])
    if I1 != I2:
        dis_I += 1
        print("I disagreement", r["graph"], r["idx"], r["ef"], I1, I2)
    k2 = (r["graph"], r["idx"], e, f)
    if k2 not in h2:
        miss += 1
    elif h2[k2] != A["n_e"]:
        dis_n += 1
        print("n_e disagreement", k2, h2[k2], A["n_e"])
    holds = ((I1[0] + I1[1]) // 2 - A["n_e"]) % 2 == 0
    cnt[(r["graph"], A["kappa_e"], A["n_e"], I1[0], I1[1], holds)] += 1
print("records", total, "I method1/method2 disagreements", dis_I,
      "n_e H3/H2 disagreements", dis_n, "H3 records without H2 match", miss)
print("(graph, kappa_e, n_e, I_pq, I_pq', C-L3 holds) -> K bases")
for k in sorted(cnt):
    print(" ", k, "->", cnt[k])
fail = Counter()
for k, v in cnt.items():
    fail[(k[0], k[5])] += v
print("(graph, C-L3 holds) -> K bases")
for k in sorted(fail):
    print(" ", k, "->", fail[k])
