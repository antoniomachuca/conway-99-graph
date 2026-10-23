"""Screen of the twin-point codeword laws on every control with a twin edge (k-general versions).
EXPLORED.  Same letter conventions as codes854.py / codes854_milp.py:

  twin edge i0, p = 2 i0 (even end), p' = p + 1, W = far vertices not meeting E_i0;
  Phi(y) = {z : {p,z} ~ y}, Psi(y) = {z : {p',z} ~ y};
  letter_s(y) = ('e', sign z) if y has its point z in E_s; ('F', sign z) if Phi(y) has z in E_s;
                ('P', sign z) if Psi(y) has z in E_s; None otherwise (impossible at k = 14);
  sign z = +1 for the even end of E_s, -1 for the odd end.
 C1  Phi: W -> NT(N_p) bijective.                       (k-general)
 PSI Psi(y) = t Phi(t y).                               (k-general)
 C4  #{y : z in Phi(y), x in Phi(ty)} = 2, z, x in different edges.     (k-general)
 BAL for s != s'', letter lam at s'' (not None), pos pi at s:
     sum of sign_s(y) over y with letter_s''(y) = lam and pos_s(y) = pi is 0.   (k-general)
 EQ  the 7-part partition (6 letters + None) of every edge s is equitable with the matrix of
     11_sparse_cubes.md (letters: 1/1 within an X pair, 1 same sign, 2 opposite sign; None).
 D2  two vertices of W agree in at most 2 - [adjacent] letters (from A_W^2 >= 0).
"""
import collections
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import z2_sparse_ctl as ctl  # noqa: E402

C = ctl.load()
tally = collections.Counter()
for c in C:
    ctl.enrich(c)
    m, NE, X, flip = c["m"], c["NE"], c["X"], c["flip"]
    mu, nu = c["mu"], c["nu"]
    k = 2 * m
    idx = {pq: i for i, pq in enumerate(NE)}
    F = lambda a, b: idx[(min(a, b), max(a, b))]
    twin = [i for i in range(m) if all(mu[q][u] == u ^ 1 and nu[q][u] == u ^ 1
                                       for q in (2 * i, 2 * i + 1) for u in mu[q])]
    for i0 in twin:
        p, pp = 2 * i0, 2 * i0 + 1
        Npts = [z for z in range(k) if z // 2 != i0]
        edges = sorted({z // 2 for z in Npts})
        W = [y for y, (a, b) in enumerate(NE) if a // 2 != i0 and b // 2 != i0]
        Phi = {y: frozenset(z for z in Npts if X[y][F(p, z)]) for y in W}
        Psi = {y: frozenset(z for z in Npts if X[y][F(pp, z)]) for y in W}
        sgn = lambda z: 1 if z % 2 == 0 else -1
        NT = {frozenset((a, b)) for a in Npts for b in Npts if a // 2 != b // 2}
        ok_c1 = sorted(map(sorted, Phi.values())) == sorted(map(sorted, NT))
        ok_psi = all(Psi[y] == frozenset(z ^ 1 for z in Phi[flip[y]]) for y in W)
        cnt = collections.Counter()
        for y in W:
            for z in Phi[y]:
                for x in Phi[flip[y]]:
                    cnt[(z, x)] += 1
        ok_c4 = all(cnt[(z, x)] == 2 for z in Npts for x in Npts if z // 2 != x // 2)

        def letter(y, s):
            for z in NE[y]:
                if z // 2 == s:
                    return ("e", sgn(z))
            for z in Phi[y]:
                if z // 2 == s:
                    return ("F", sgn(z))
            for z in Psi[y]:
                if z // 2 == s:
                    return ("P", sgn(z))
            return None
        L = {y: {s: letter(y, s) for s in edges} for y in W}
        ok_bal = True
        for s, s2 in itertools.permutations(edges, 2):
            sums = collections.Counter()
            for y in W:
                lam, ls = L[y][s2], L[y][s]
                if lam is None or ls is None:
                    continue
                sums[(lam, ls[0])] += ls[1]
            ok_bal &= all(v == 0 for v in sums.values())
        # EQ: equitable partition check
        ok_eq = True
        nbW = {y: [y2 for y2 in W if X[y][y2]] for y in W}
        for s in edges:
            for y in W:
                ly = L[y][s]
                cnts = collections.Counter(L[y2][s] for y2 in nbW[y])
                for lam in [(pp_, g) for pp_ in "eFP" for g in (1, -1)]:
                    if ly is None:
                        pred = 2
                    elif lam[0] == ly[0]:
                        pred = 1
                    else:
                        pred = 1 if lam[1] == ly[1] else 2
                    ok_eq &= cnts[lam] == pred
        ok_d2 = all(sum(1 for s in edges if L[y][s] is not None and L[y][s] == L[y2][s]) <= 2 - X[y][y2]
                    for y, y2 in itertools.combinations(W, 2))
        nnone = sum(1 for y in W for s in edges if L[y][s] is None)
        tally[(c["graph"], "C1", ok_c1, "PSI", ok_psi, "C4", ok_c4, "BAL", ok_bal, "EQ", ok_eq,
               "D2", ok_d2, "None letters", nnone)] += 1
for kk, v in sorted(tally.items(), key=str):
    print(kk, v)
