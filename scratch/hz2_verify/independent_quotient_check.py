"""Track F: independent re-check of the hZ2 quotient identities (EXPLORED, numerical).

Independent of scripts/z2_bvls_positive_control.py: BvLS(243) is built here as the Cayley
graph Cay(F_243, {+-z : z^11 = 1}) from field arithmetic (not from the ternary Golay code),
orbit representatives are chosen at random (sign gauge), and each identity is checked
together with a deliberately wrong variant that must FAIL (negative control on the checker).

Identities (k = valency, n_e = k/2 matching edges, Delta = far vertices of the fixed root):
  partner:  common neighbours of y, ty form one t-orbit; reciprocal; Q[O,O'] = 2 iff O' = O*
  (U)   Q^2 + Q = (k-2) I + 4 J - M          M[O,O'] = |e(O) & e(O')|, M[O,O] = 2
  (Ue)  sum_{O' : i in e(O')} Q[O,O'] = 4 - 2 [i in e(O)]
  (S)   Sig^2 + Sig = (k-2) I - G             G = sum_i g_i g_i^T
  (So)  Sig g_i = 0
Run: python3 -I scratch/hz2_verify/independent_quotient_check.py
"""
import itertools
import random

import numpy as np


def f3_field(deg, modpoly):
    """F_{3^deg} as tuples of coefficients (low degree first), modpoly monic of degree deg."""
    def mul(a, b):
        prod = [0] * (2 * deg - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                prod[i + j] = (prod[i + j] + x * y) % 3
        for d in range(2 * deg - 2, deg - 1, -1):
            c = prod[d]
            if c:
                for k in range(deg + 1):
                    prod[d - deg + k] = (prod[d - deg + k] - c * modpoly[k]) % 3
        return tuple(prod[:deg])
    return mul


def bvls_field():
    deg = 5
    # x^5 + 2x + 1 is irreducible over F_3 (checked below by the order of x).
    modpoly = [1, 2, 0, 0, 0, 1]
    mul = f3_field(deg, modpoly)
    one = (1, 0, 0, 0, 0)
    elems = list(itertools.product(range(3), repeat=deg))
    nonzero = [e for e in elems if any(e)]

    def power(a, n):
        r = one
        for _ in range(n):
            r = mul(r, a)
        return r
    x = (0, 1, 0, 0, 0)
    # primitive: order 242 = 2 * 11^2
    assert power(x, 242) == one and power(x, 121) != one and power(x, 22) != one
    z = power(x, 22)  # order 11
    roots = {one}
    cur = one
    for _ in range(11):
        cur = mul(cur, z)
        roots.add(cur)
    assert len(roots) == 11
    conn = roots | {tuple((-c) % 3 for c in r) for r in roots}
    assert len(conn) == 22
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    A = np.zeros((n, n), dtype=int)
    for e in elems:
        for s in conn:
            A[idx[e], idx[tuple((a + b) % 3 for a, b in zip(e, s))]] = 1
    t = [idx[tuple((-a) % 3 for a in e)] for e in elems]
    return A, t


def paley9_field():
    # F_9 = F_3[x]/(x^2 + 1)
    mul = f3_field(2, [1, 0, 1])
    elems = list(itertools.product(range(3), repeat=2))
    squares = {mul(e, e) for e in elems if any(e)}
    idx = {e: i for i, e in enumerate(elems)}
    A = np.zeros((9, 9), dtype=int)
    for e in elems:
        for s in squares:
            A[idx[e], idx[tuple((a + b) % 3 for a, b in zip(e, s))]] = 1
    t = [idx[tuple((-a) % 3 for a in e)] for e in elems]
    return A, t


def check(name, A, t, rng):
    n = len(A)
    k = int(A[0].sum())
    I_n = np.eye(n, dtype=int)
    J_n = np.ones((n, n), dtype=int)
    assert (A == A.T).all() and not A.diagonal().any()
    # lambda = 1, mu = 2 written as A^2 + A = (k-2) I + 2 J  (independent form)
    lam_mu = (A @ A + A == (k - 2) * I_n + 2 * J_n).all()
    fixed = [v for v in range(n) if t[v] == v]
    aut = all(A[t[i], t[j]] == A[i, j] for i in range(n) for j in range(n))
    r = fixed[0]
    N = [v for v in range(n) if A[r, v]]
    D = [v for v in range(n) if v != r and not A[r, v]]
    res = {"lambda=1,mu=2": lam_mu, "t automorphism": aut, "one fixed vertex": len(fixed) == 1}
    # matching edges of N(r): {p, t p}
    E = []
    seen = set()
    for p in N:
        if p not in seen:
            E.append((p, t[p]))
            seen |= {p, t[p]}
    ne = len(E)
    end = {}
    for i, (p, q) in enumerate(E):
        end[p] = (i, +1)
        end[q] = (i, -1)
    pts = {y: [p for p in N if A[y, p]] for y in D}
    res["each far vertex sees 2 points on distinct edges"] = all(
        len(v) == 2 and end[v[0]][0] != end[v[1]][0] for v in pts.values())
    # orbits with random representative (sign gauge)
    orbit_of, reps = {}, []
    for y in D:
        if y not in orbit_of:
            pair = [y, t[y]]
            rng.shuffle(pair)
            orbit_of[y] = orbit_of[t[y]] = len(reps)
            reps.append(pair[0])
    m = len(reps)
    res["t fixed-point-free on Delta, y !~ ty"] = all(t[y] != y and not A[y, t[y]] for y in D)
    # partner: common neighbours of y and t y
    part = {}
    ok_part = True
    for o, y in enumerate(reps):
        c = [w for w in range(n) if A[y, w] and A[w, t[y]]]
        ok_part &= len(c) == 2 and t[c[0]] == c[1] and c[0] in orbit_of
        part[o] = orbit_of[c[0]]
    res["partner = one t-orbit in Delta"] = ok_part
    res["reciprocity O** = O, O* != O"] = all(part[part[o]] == o and part[o] != o for o in part)
    Q = np.zeros((m, m), dtype=int)
    Sg = np.zeros((m, m), dtype=int)
    for o, y in enumerate(reps):
        for o2, y2 in enumerate(reps):
            Q[o, o2] = A[y, y2] + A[y, t[y2]]
            Sg[o, o2] = A[y, y2] - A[y, t[y2]]
    res["Q, Sig symmetric; zero diagonal"] = ((Q == Q.T).all() and (Sg == Sg.T).all()
                                              and not Q.diagonal().any() and not Sg.diagonal().any())
    res["Q = 2 exactly at the partner"] = all(
        (Q[o, o2] == 2) == (o2 == part[o]) for o in range(m) for o2 in range(m))
    res["Sig != 0 iff Q = 1"] = ((Sg != 0) == (Q == 1)).all()
    e = [{end[p][0] for p in pts[y]} for y in reps]
    M = np.array([[len(e[a] & e[b]) for b in range(m)] for a in range(m)])
    g = np.zeros((ne, m), dtype=int)
    for o, y in enumerate(reps):
        for p in pts[y]:
            i, s = end[p]
            g[i, o] = s
    G = g.T @ g
    I_m = np.eye(m, dtype=int)
    J_m = np.ones((m, m), dtype=int)
    res["(U)  Q^2+Q = (k-2)I + 4J - M"] = (Q @ Q + Q == (k - 2) * I_m + 4 * J_m - M).all()
    res["(Ue) row sums over edge i = 4 - 2[i in e(O)]"] = all(
        sum(Q[o, o2] for o2 in range(m) if i in e[o2]) == 4 - 2 * (i in e[o])
        for o in range(m) for i in range(ne))
    res["(S)  Sig^2+Sig = (k-2)I - G"] = (Sg @ Sg + Sg == (k - 2) * I_m - G).all()
    res["(So) Sig g_i = 0"] = not (Sg @ g.T).any()
    res["G = (k-2) * projector (g_i orthogonal, |g_i|^2 = k-2)"] = (
        (g @ g.T == (k - 2) * np.eye(ne, dtype=int)).all())
    # negative controls: wrong variants must fail
    neg = {
        "(U) with M[O,O] = 0": (Q @ Q + Q == (k - 2) * I_m + 4 * J_m - (M - 2 * I_m)).all(),
        "(U) with (k-4) I": (Q @ Q + Q == (k - 4) * I_m + 4 * J_m - M).all(),
        "(S) with +G": (Sg @ Sg + Sg == (k - 2) * I_m + G).all(),
        "(S) with (k-4) I": (Sg @ Sg + Sg == (k - 4) * I_m - G).all(),
        "(Ue) with 4 - [i in e(O)]": all(
            sum(Q[o, o2] for o2 in range(m) if i in e[o2]) == 4 - (i in e[o])
            for o in range(m) for i in range(ne)),
    }
    print(f"== {name}: n={n} k={k} edges={ne} orbits={m}")
    for key, val in res.items():
        print(f"  {'OK  ' if val else 'FAIL'} {key}")
    for key, val in neg.items():
        print(f"  {'neg-control rejects' if not val else 'NEG-CONTROL ACCEPTED (checker vacuous?)'}: {key}")
    return all(res.values()) and not any(neg.values())


if __name__ == "__main__":
    rng = random.Random(20261018)
    ok = check("Paley(9) via F_9", *paley9_field(), rng)
    ok &= check("BvLS(243) via F_243, 11th roots", *bvls_field(), rng)
    print("ALL IDENTITIES HOLD, ALL NEGATIVE CONTROLS REJECTED" if ok else "SOME CHECK FAILED")
    raise SystemExit(0 if ok else 1)
