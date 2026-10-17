"""Positive controls for the hZ2 block analysis (docs/hZ2_block_analysis.md).

Two known strongly regular graphs with lambda = 1, mu = 2 have an involution with exactly
one fixed vertex: Paley(9) = srg(9, 4, 1, 2) and the Berlekamp-van Lint-Seidel graph
srg(243, 22, 1, 2), both Cayley graphs on abelian groups with x -> -x.  Every identity the
analysis derives from lambda = 1, mu = 2 and the block structure alone must hold for them
with k in place of 14.  This script checks those identities.

Status: EXPLORED (numerical checks on positive controls; not a proof for k = 14).
Run: python3 -I scripts/z2_bvls_positive_control.py   (needs numpy)
"""
import collections
import itertools

import numpy as np


def cayley(elems, add, neg, conn):
    idx = {v: i for i, v in enumerate(elems)}
    n = len(elems)
    A = np.zeros((n, n), dtype=int)
    for v in elems:
        for s in conn:
            A[idx[v], idx[add(v, s)]] = 1
    t = np.array([idx[neg(v)] for v in elems])
    return A, t


def bvls():
    """BvLS graph: F3^5, connection set +-(x^i mod g), g the ternary Golay generator."""
    def polymod(a, g):
        a = a[:]
        while len(a) >= len(g):
            c = a[-1] % 3
            if c:
                sh = len(a) - len(g)
                for k in range(len(g)):
                    a[sh + k] = (a[sh + k] - c * g[k]) % 3
            a.pop()
        return a + [0] * (len(g) - 1 - len(a))
    for g in ([2, 0, 1, 2, 1, 1], [2, 2, 1, 2, 0, 1]):
        if all(v == 0 for v in polymod([2] + [0] * 10 + [1], g)):
            break
    cols = [tuple(polymod([0] * i + [1], g)) for i in range(11)]
    conn = set(cols) | {tuple((-v) % 3 for v in c) for c in cols}
    assert len(conn) == 22
    elems = list(itertools.product(range(3), repeat=5))
    return cayley(elems, lambda v, s: tuple((a + b) % 3 for a, b in zip(v, s)),
                  lambda v: tuple((-a) % 3 for a in v), conn)


def paley9():
    """Paley(9): F9 = F3[i]/(i^2 + 1), x ~ y iff x - y is a nonzero square."""
    elems = [(a, b) for a in range(3) for b in range(3)]
    mul = lambda x, y: ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)
    conn = {mul(x, x) for x in elems if x != (0, 0)}
    return cayley(elems, lambda v, s: ((v[0] + s[0]) % 3, (v[1] + s[1]) % 3),
                  lambda v: ((-v[0]) % 3, (-v[1]) % 3), conn)


def analyze(name, A, t):
    n = len(A)
    k = int(A[0].sum())
    m = k // 2
    I = np.eye(n, dtype=int)
    J = np.ones((n, n), dtype=int)
    assert (A @ A == k * I + A + 2 * (J - I - A)).all(), "not lambda = 1, mu = 2"
    assert all(A[t[i], t[j]] == A[i, j] for i in range(n) for j in range(n))
    r = [i for i in range(n) if t[i] == i]
    assert len(r) == 1
    r = r[0]
    print(f"== {name}: n={n} k={k} m={m}, unique fixed vertex {r}")
    N = [v for v in range(n) if A[r, v]]
    Dl = [v for v in range(n) if v != r and not A[r, v]]
    alpha1 = sum(A[x, t[x]] for x in range(n))
    print("alpha1 = k:", alpha1 == k, "| t swaps each matching edge of N(r):",
          all(A[x, t[x]] and A[r, t[x]] for x in N), "| no y in Delta adjacent to t y:",
          not any(A[y, t[y]] for y in Dl))
    edge, E = {}, []
    for x in N:
        if x not in edge:
            edge[x] = edge[t[x]] = len(E)
            E.append((x, t[x]))
    pts = {y: tuple(sorted(p for p in N if A[y, p])) for y in Dl}
    assert all(len(p) == 2 and edge[p[0]] != edge[p[1]] for p in pts.values())
    orb, O = {}, []
    for y in Dl:
        if y not in orb:
            orb[y] = orb[t[y]] = len(O)
            O.append((y, t[y]))
    no = len(O)
    ep = [frozenset(edge[p] for p in pts[O[o][0]]) for o in range(no)]
    part = {}
    for o, (y, ty) in enumerate(O):
        c = [w for w in range(n) if A[y, w] and A[w, ty]]
        assert len(c) == 2 and t[c[0]] == c[1] and all(w in orb for w in c)
        part[o] = orb[c[0]]
    assert all(part[part[o]] == o and part[o] != o for o in part)
    Q = np.zeros((no, no), dtype=int)
    for o, (y, _) in enumerate(O):
        for z in Dl:
            if A[y, z]:
                Q[o, orb[z]] += 1
    M = np.array([[len(ep[a] & ep[b]) for b in range(no)] for a in range(no)])
    In = np.eye(no, dtype=int)
    Jn = np.ones((no, no), dtype=int)
    print(f"orbits on Delta: {no}; partner pairing is a perfect matching:",
          all(Q[o, part[o]] == 2 for o in range(no)), "| one entry 2 per row of Q:",
          set((Q == 2).sum(1).tolist()) == {1})
    print("(U)  Q^2 + Q = (k-2)I + 4J - M:", (Q @ Q + Q == (k - 2) * In + 4 * Jn - M).all())
    print("(Ue) sum_{O' : v in e(O')} Q[O,O'] = 4 - 2[v in e(O)]:",
          all(sum(Q[o, o2] for o2 in range(no) if v in ep[o2]) == 4 - 2 * (v in ep[o])
              for o in range(no) for v in range(m)))

    def s(o, i):
        for p in pts[O[o][0]]:
            if edge[p] == i:
                return 1 if p == E[i][0] else -1
        return 0
    Sig = np.zeros((no, no), dtype=int)
    for o in range(no):
        for o2 in range(no):
            if Q[o, o2] == 1:
                Sig[o, o2] = 1 if A[O[o][0], O[o2][0]] else -1
    G = np.array([[sum(s(a, i) * s(b, i) for i in range(m)) for b in range(no)] for a in range(no)])
    gvecs = [np.array([s(o, i) for o in range(no)]) for i in range(m)]
    print("(S)  Sigma^2 + Sigma = (k-2)I - G:", (Sig @ Sig + Sig == (k - 2) * In - G).all(),
          "| (So) Sigma g_i = 0:", all((Sig @ g == 0).all() for g in gvecs))
    X = A[np.ix_(Dl, Dl)]
    for lab, mat in (("Q", Q), ("Sigma", Sig), ("X", X)):
        ev = np.round(np.linalg.eigvalsh(mat.astype(float)), 6) + 0.0
        print(f"spectrum {lab}:", sorted(collections.Counter(ev.tolist()).items()))
    typ = collections.Counter(int(M[o, part[o]]) for o in range(no))
    print("partner type |e(O) & e(O*)| distribution:", dict(typ))
    print("triangles: total", int(np.trace(np.linalg.matrix_power(A, 3))) // 6,
          "| inside Delta", int(np.trace(np.linalg.matrix_power(X, 3))) // 6)


if __name__ == "__main__":
    analyze("Paley(9)", *paley9())
    analyze("BvLS(243)", *bvls())
