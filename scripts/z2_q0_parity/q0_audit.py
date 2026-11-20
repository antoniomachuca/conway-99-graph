"""Audit of the q0 MILP row encoding against all 363 controls at m = 11.  EXPLORED.

Builds the same rows as q0_rows.build_rows, plugs the actual assignment of every
control (x = Phi_0 indicator, m/n = star map bits, K = its actual kind-2 graph) and
checks every integer row.  A row that fails here is an encoding bug or a wrong
identity; the MILP verdicts are worthless until this prints zero failures.

Usage: python3 -I q0_audit.py Q0_CTL.pkl
"""
import pickle
import sys
from collections import Counter

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import q0_rows as qr  # noqa: E402

CTL = pickle.load(open(sys.argv[1], "rb"))
FAILS = Counter()
HOLDS = Counter()
NOTES = []


def audit(c):
    m = c["m"]
    if m < 4:
        return
    L = qr.layout(m)
    rows = qr.build_rows(L, K_edges=set(map(tuple, c["K"])), include_x=True)
    NE, mu, nu, phi = c["NE"], c["mu"], c["nu"], c["phi"]
    psets, widx, xv = L["psets"], L["widx"], L["xv"]
    # assignment
    val = [0] * L["nv_tot"]
    for v, pair in enumerate(NE):
        fs = frozenset(pair)
        if 0 in pair or 1 in pair:
            continue
        S = phi[0][v]
        val[xv[(widx[fs], psets.index(S))]] = 1
    for q in range(2 * m):
        pts = [z for z in range(2 * m) if z // 2 != q // 2]
        for a in pts:
            for b in pts:
                if a != b:
                    val[qr.mget(L, q, a, b)] = int(mu[q][a] == b)
                    val[qr.nget(L, q, a, b)] = int(nu[q][a] == b)
    for fam, cnt, lb, ub in rows:
        s = sum(v * val[i] for i, v in cnt.items())
        ok = lb <= s <= ub
        HOLDS[fam] += ok
        FAILS[fam] += not ok
        if not ok and FAILS[fam] <= 3:
            NOTES.append(f"FAIL {fam} {c['graph']} a={c['a']} sum={s} want [{lb},{ub}] "
                         f"coef {sorted(cnt.items())[:6]}...")
            # identify involved variables
            dec = [L["names"][i] for i in cnt]
            NOTES.append(f"   names {dec[:8]} vals {[val[i] for i in cnt][:8]}")


for c in CTL:
    audit(c)
print("HOLDS:", dict(HOLDS))
print("FAILS:", dict(FAILS))
for n in NOTES[:12]:
    print(" ", n)
