"""Screens of the one-line identities of docs/hz2_paths/14 §5 on the controls.  EXPLORED.

  python3 -I q0_line_screen.py Q0_CTL.pkl [BVLS_LIMIT]

Anchor point p = 0 of edge 0, L0 = {a, p, p'}, N(L0) = the 12 + 12 + 12 (general m:
3 (2m - 2)) vertices adjacent to exactly one vertex of L0 (points of Y, far vertices through p,
far vertices through p'), W = far vertices avoiding edge 0.  C is the W x N(L0) adjacency,
A_N the adjacency inside N(L0) (a cubic graph), A_W the adjacency inside W.

  INT   A_W C = 2 J - C (I + A_N)                                  (lambda/mu between W and N(L0))
  CTC   C^T C = (k - 2) I + 2 J - B_parts - A_N - A_N^2              (B_parts: same neighbour in L0)
  SPEC  every eigenvalue of A_W other than k - 6 is r, s, or -1 - alpha for an eigenvalue alpha
        of A_N on the complement of the three part indicators, with multiplicities
  LINE  each v in W lies on (m - 6) + d2(v) + n0(v) lines inside W, where d2(v) counts the
        lines through v with two far vertices through edge 0 and n0(v) the points x of v with
        mu_x(other point) in edge 0
  TW    #lines inside W = (2(m-1)(m-2)(m-6) + 6(m-1) - 3 c_p) / 3, c_p = #{z : nu~_p(z) = z'}
"""
import collections
import pickle
import sys

import numpy as np

CTL = pickle.load(open(sys.argv[1], "rb"))
LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 20
TALLY = collections.Counter()


def screen(c):
    m = c["m"]
    k = 2 * m
    if m < 4:
        return
    NE, X = c["NE"], np.asarray(c["X"], dtype=np.int64)
    idx = {pq: i for i, pq in enumerate(NE)}
    p, pt = 0, 1
    Y = [z for z in range(k) if z // 2 != 0]
    F = lambda a, b: idx[(min(a, b), max(a, b))]
    W = [v for v, (x, y) in enumerate(NE) if x // 2 != 0 and y // 2 != 0]
    S0p = [F(p, z) for z in Y]
    S0q = [F(pt, z) for z in Y]
    # N(L0) ordered: points of Y, then {p, z}, then {p', z}
    nW, n = len(W), 3 * len(Y)
    C = np.zeros((nW, n), dtype=np.int64)
    for i, v in enumerate(W):
        x, y = NE[v]
        for j, z in enumerate(Y):
            C[i, j] = int(z in (x, y))
            C[i, len(Y) + j] = X[v, S0p[j]]
            C[i, 2 * len(Y) + j] = X[v, S0q[j]]
    AN = np.zeros((n, n), dtype=np.int64)
    for j, z in enumerate(Y):
        AN[j, Y.index(z ^ 1)] = 1                      # z ~ z'
        AN[j, len(Y) + j] = AN[len(Y) + j, j] = 1      # z ~ {p, z}
        AN[j, 2 * len(Y) + j] = AN[2 * len(Y) + j, j] = 1
    far = S0p + S0q
    for a_ in range(2 * len(Y)):
        for b_ in range(2 * len(Y)):
            AN[len(Y) + a_, len(Y) + b_] = X[far[a_], far[b_]]
    assert (AN == AN.T).all() and (AN.sum(1) == 3).all()
    AW = X[np.ix_(W, W)]
    J = np.ones((nW, n), dtype=np.int64)
    TALLY["INT ok" if (AW @ C == 2 * J - C @ (np.eye(n, dtype=np.int64) + AN)).all()
          else "INT FAIL"] += 1
    parts = np.zeros((n, n), dtype=np.int64)
    for blk in range(3):
        sl = slice(blk * len(Y), (blk + 1) * len(Y))
        parts[sl, sl] = 1
    rhs = (k - 2) * np.eye(n, dtype=np.int64) + 2 * np.ones((n, n), dtype=np.int64) - parts - AN - AN @ AN
    TALLY["CTC ok" if (C.T @ C == rhs).all() else "CTC FAIL"] += 1
    # SPEC
    r = (-1 + np.sqrt(4 * k - 7)) / 2
    s = (-1 - np.sqrt(4 * k - 7)) / 2
    U = np.zeros((n, 3))
    for blk in range(3):
        U[blk * len(Y):(blk + 1) * len(Y), blk] = 1
    Qb, _ = np.linalg.qr(U)
    P = np.eye(n) - Qb @ Qb.T
    evN = np.linalg.eigvalsh(P @ AN @ P)
    # P A_N P has the 3 removed directions as eigenvalue 0; drop three eigenvalues closest to 0
    order = np.argsort(np.abs(evN))
    evN = np.sort(np.delete(evN, order[:3]))
    evW = list(np.sort(np.linalg.eigvalsh(AW.astype(float))))
    ok = abs(evW[-1] - (k - 6)) < 1e-6
    evW = evW[:-1]
    # C g = 0 exactly when (k - 2) - alpha - alpha^2 = 0, i.e. alpha in {r, s}
    pred = [-1 - a for a in evN if abs((k - 2) - a - a * a) > 1e-6]
    rest = list(evW)
    for t in pred:
        j = min(range(len(rest)), key=lambda q: abs(rest[q] - t))
        if abs(rest[j] - t) > 1e-6:
            ok = False
            break
        rest.pop(j)
    ok = ok and all(min(abs(e - r), abs(e - s)) < 1e-6 for e in rest)
    TALLY["SPEC ok" if ok else "SPEC FAIL"] += 1
    nr = sum(1 for e in rest if abs(e - r) < 1e-6)
    TALLY[f"SPEC multiplicity of r={r:g} from ker C^T at m={m}: {nr}"] += 1
    # LINE and TW
    mu = c["mu"]
    nu = c["nu"]
    A2 = AW @ AW
    tri = (A2 * AW).sum(1) // 2                        # triangles of A_W at each vertex
    lines_ok = True
    for i, v in enumerate(W):
        x, y = NE[v]
        nbp = [z for z in Y if X[v, F(p, z)]]
        nbq = [z for z in Y if X[v, F(pt, z)]]
        d2 = sum(1 for z in nbp for w in nbq if X[F(p, z), F(pt, w)])
        n0 = int(mu[x][y] // 2 == 0) + int(mu[y][x] // 2 == 0)
        if tri[i] != (m - 6) + d2 + n0:
            lines_ok = False
    TALLY["LINE ok" if lines_ok else "LINE FAIL"] += 1
    cp = sum(1 for z in Y if nu[p][z] == z ^ 1)
    TW = int(tri.sum()) // 3
    form = (2 * (m - 1) * (m - 2) * (m - 6) + 6 * (m - 1) - 3 * cp)
    TALLY["TW ok" if 3 * TW == form else "TW FAIL"] += 1


seen = collections.Counter()
for c in CTL:
    if c["graph"] == "BvLS" and seen["BvLS"] >= LIMIT:
        continue
    seen[c["graph"]] += 1
    screen(c)
print("controls:", dict(seen))
for key in sorted(TALLY):
    print(f"  {key}: {TALLY[key]}")
