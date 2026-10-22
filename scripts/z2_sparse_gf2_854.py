"""Is the 854 twin-point linear system (core854.build rows) consistent modulo a prime q, ignoring the
0/1 bounds?  An inconsistency is a certificate: a combination of rows equal to 0 = nonzero mod q.
Probe (EXPLORED).  Usage: python3 -I gf2_854.py SPEC q"""
import sys

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import z2_sparse_core854 as cc  # noqa: E402

spec, q = sys.argv[1].split(","), int(sys.argv[2])
opts = cc.options()
rows = cc.build(opts, spec)
n = len(opts)
# each row: (dict coef, rhs) as list mod q, with row-origin tracking for the certificate
R = []
for k, (c, l, h) in enumerate(rows):
    assert l == h
    vec = [0] * (n + 1)
    for i, v in c.items():
        vec[i] = v % q
    vec[n] = int(l) % q
    R.append((vec, {k: 1}))
pivots = []
inconsistent = None
for idx in range(len(R)):
    vec, comb = R[idx]
    vec = vec[:]
    comb = dict(comb)
    for (pc, pvec, pcomb) in pivots:
        if vec[pc]:
            f = vec[pc]
            vec = [(a - f * b) % q for a, b in zip(vec, pvec)]
            for kk, vv in pcomb.items():
                comb[kk] = (comb.get(kk, 0) - f * vv) % q
            comb = {kk: vv for kk, vv in comb.items() if vv}
    nz = next((j for j in range(n) if vec[j]), None)
    if nz is None:
        if vec[n]:
            inconsistent = comb
            break
        continue
    inv = pow(vec[nz], q - 2, q)
    vec = [(a * inv) % q for a in vec]
    comb = {kk: (vv * inv) % q for kk, vv in comb.items()}
    pivots.append((nz, vec, comb))
print(f"{sys.argv[1]} mod {q}: rows {len(rows)}, rank so far {len(pivots)}, "
      + ("INCONSISTENT" if inconsistent is not None else "consistent"))
if inconsistent is not None:
    print("certificate uses", len(inconsistent), "rows")

if inconsistent is not None and "show" in sys.argv:
    # label rows in build order: 30 orbit rows, then C1 (60), C4 (60), M1?, BAL rows
    labels = []
    for oi in range(30):
        labels.append(("orbit", cc.reps[oi]))
    if "C1" in spec:
        for pr in cc.NT:
            labels.append(("C1", tuple(sorted(pr))))
    if "C4" in spec:
        import itertools
        for z, x in itertools.combinations(cc.P, 2):
            if cc.edge(z) != cc.edge(x):
                labels.append(("C4", (z, x)))
    if "M1" in spec:
        for z, x in itertools.permutations(cc.P, 2):
            if cc.edge(z) != cc.edge(x):
                labels.append(("M1", (z, x)))
    nb = len(rows) - len(labels)
    print("BAL rows:", nb)
    from collections import Counter
    kinds = Counter()
    for k in sorted(inconsistent):
        lab = labels[k] if k < len(labels) else ("BAL", k - len(labels))
        kinds[lab[0]] += 1
        print(k, lab, "rhs", rows[k][1])
    print(kinds)
    # independent re-check of the certificate
    tot = {}
    rhs = 0
    for k in inconsistent:
        c, l, h = rows[k]
        for i, v in c.items():
            tot[i] = (tot.get(i, 0) + v) % 2
        rhs = (rhs + int(l)) % 2
    print("re-check: nonzero coefficients mod 2:", sum(1 for v in tot.values() if v), "rhs mod 2:", rhs)
