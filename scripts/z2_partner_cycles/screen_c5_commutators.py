"""Prompt 45 candidate C5 (EXPLORED screen): are Pi (partner) or Mt (mate) polynomials in Q?
A necessary condition is [Q, Pi] = 0 or [Q, Mt] = 0. Computed with the cached Q of q0_ctl.pkl
(method 1) and with Q rebuilt from NE and X (method 2); Pi and Mt from the rebuilt adjacency.
Also: mult of eigenvalue -2 of B_P = B^T Pi B (partner graph on bases) vs number of non-loop
cycles (PC2 form of prompt 45 section 2), for the record.
"""
import json
import pickle
import sys
from collections import Counter, defaultdict

import numpy as np

PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"
OUT = "/Users/antoniomachuca/conway_scratch/partner_cycles_p45/screen_c5_commutators.json"


def main():
    data = pickle.load(open(PKL, "rb"))
    tab = Counter()
    for e in data:
        m = int(e["m"]); k = 2 * m
        NE = [tuple(int(v) for v in pq) for pq in e["NE"]]
        nf = len(NE)
        X = np.asarray(e["X"], dtype=np.int64)
        flip = [int(v) for v in e["flip"]]
        rep = [int(r) for r in e["rep"]]
        no = len(rep)
        orb = {}
        for o, r in enumerate(rep):
            orb[r] = orb[flip[r]] = o
        Q2 = np.zeros((no, no), dtype=np.int64)
        for o, r in enumerate(rep):
            for z in np.nonzero(X[r])[0]:
                Q2[o, orb[int(z)]] += 1
        Q1 = np.asarray(e["Q"], dtype=np.int64)
        assert (Q1 == Q2).all()
        base = [frozenset((NE[r][0] // 2, NE[r][1] // 2)) for r in rep]
        Pi = np.zeros((no, no), dtype=np.int64)
        for o, r in enumerate(rep):
            com = [int(z) for z in np.nonzero(X[r] & X[flip[r]])[0]]
            assert len(com) == 2
            Pi[o, orb[com[0]]] = 1
        assert (Pi == Pi.T).all() and (Pi.sum(1) == 1).all() and not np.diag(Pi).any()
        bases = sorted(set(base), key=sorted)
        bi = {b: i for i, b in enumerate(bases)}
        B = np.zeros((no, len(bases)), dtype=np.int64)
        for o in range(no):
            B[o, bi[base[o]]] = 1
        Mt = B @ B.T - np.eye(no, dtype=np.int64)
        BP = B.T @ Pi @ B
        ev = np.linalg.eigvalsh(BP.astype(float))
        mult_m2 = int(np.sum(np.abs(ev + 2) < 1e-8))
        # cycles of the base graph
        adj = defaultdict(list)
        for o in range(no):
            adj[bi[base[o]]].append(bi[base[int(np.argmax(Pi[o]))]])
        seen, ncyc, nloop = set(), 0, 0
        for b in range(len(bases)):
            if b in seen:
                continue
            st, comp = [b], set()
            while st:
                c = st.pop()
                if c in comp:
                    continue
                comp.add(c); st += adj[c]
            seen |= comp
            if len(comp) == 1:
                nloop += 1
            else:
                ncyc += 1
        for name, Q in (("cached", Q1), ("rebuilt", Q2)):
            c1 = int(np.abs(Q @ Pi - Pi @ Q).sum())
            c2 = int(np.abs(Q @ Mt - Mt @ Q).sum())
            c3 = int(np.abs(Pi @ Mt - Mt @ Pi).sum())
            tab[(e["graph"], name, c1 == 0, c2 == 0, c3 == 0)] += 1
        tab[(e["graph"], "mult(-2) == #non-loop cycles", mult_m2 == ncyc, ncyc, nloop)] += 1
    out = [{"key": [str(x) for x in kk], "count": v} for kk, v in sorted(tab.items(), key=str)]
    json.dump(out, open(OUT, "w"), indent=1)
    print("(graph, Q source, [Q,Pi]=0, [Q,Mt]=0, [Pi,Mt]=0): count;  PC2 spectral form rows")
    for kk, v in sorted(tab.items(), key=str):
        print(kk, v)
    return 0


if __name__ == "__main__":
    sys.exit(main())
