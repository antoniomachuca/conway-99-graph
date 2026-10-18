"""Positive-control checks for the twin analysis of hZ2 (docs/hZ2_twin.md, Track C).

Separate from scripts/z2_bvls_positive_control.py (owned by the verifier track); the two graph
constructions are imported from there unchanged.  For Paley(9) = srg(9, 4, 1, 2) and the
Berlekamp-van Lint-Seidel graph srg(243, 22, 1, 2), each with the involution x -> -x fixing only
0, this script recomputes from the adjacency matrix alone:

  * the star involutions mu_p and nu~_p = t o beta_p (docs/hZ2_twin.md section 2);
  * the identities of section 2 that do not use k = 14;
  * regularity of every edge of the graph, and the equivalence "edge {a, p} regular iff
    mu_p = t" at the fixed vertex a (section 3);
  * the quotient facts used by the all-twin obstruction (section 5): which steps hold for every
    k, and which step needs m = k/2 = 7 (saturation), reported as a count.

Both controls satisfy the twin property, so statements of the form "if not twin then ..." are
checked only vacuously; the script marks them.

Status: EXPLORED (numerical checks on two positive controls; not a proof for k = 14).
Run: python3 -I scripts/z2_twin_controls.py   (needs numpy)
"""
import importlib.util
import itertools
import pathlib
import sys

import numpy as np

_spec = importlib.util.spec_from_file_location(
    "z2pc", pathlib.Path(__file__).resolve().parent / "z2_bvls_positive_control.py")
z2pc = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(z2pc)

FAILS = []


def check(label, ok, vacuous=False):
    tag = "ok" if ok else "FAIL"
    if vacuous:
        tag += " (vacuous on this control)"
    print(f"  [{tag}] {label}")
    if not ok:
        FAILS.append(label)


def analyze(name, A, t):
    n = len(A)
    k = int(A[0].sum())
    m = k // 2
    nb = [set(np.nonzero(A[v])[0].tolist()) for v in range(n)]
    assert all(len(nb[v]) == k for v in range(n))
    for x, y in itertools.combinations(range(n), 2):
        assert len(nb[x] & nb[y]) == (1 if A[x, y] else 2), "not lambda = 1, mu = 2"
    assert all(A[t[i], t[j]] == A[i, j] for i in range(n) for j in range(n))
    fixed = [v for v in range(n) if t[v] == v]
    assert len(fixed) == 1
    a = fixed[0]
    print(f"== {name}: n={n} k={k} m={m}, fixed vertex {a}")

    def other_common(x, y, excl):
        c = (nb[x] & nb[y]) - {excl}
        assert len(c) == 1
        return next(iter(c))

    N = sorted(nb[a])
    tw = {p: t[p] for p in N}
    check("t swaps the ends of every matching edge of N(a) (alpha_1 = k at a)",
          all(A[p, tw[p]] and tw[p] in nb[a] and tw[p] != p for p in N))
    Np = {p: [u for u in N if u != p and u != tw[p]] for p in N}
    far = {(p, u): other_common(p, u, a) for p in N for u in Np[p]}
    assert len(set(far.values())) == len(N) * (len(N) - 2) // 2
    pair_of = {}
    for (p, u), y in far.items():
        pair_of.setdefault(y, set()).update({p, u})
    assert all(len(s) == 2 for s in pair_of.values())

    # Section 2.  mu_p: {p,u} ~ {p, mu_p(u)};  beta_p: {p,u} ~ {p', beta_p(u)};  nu~_p = t beta_p.
    mu, beta, nut = {}, {}, {}
    for p in N:
        for u in Np[p]:
            y = far[(p, u)]
            s1 = [v for v in Np[p] if A[y, far[(p, v)]]]
            s2 = [w for w in Np[tw[p]] if A[y, far[(tw[p], w)]]]
            assert len(s1) == 1 and len(s2) == 1, "c_y(p) = c_y(p') = 1 fails"
            mu[(p, u)] = s1[0]
            beta[(p, u)] = s2[0]
            nut[(p, u)] = tw[s2[0]]

    def is_fpf_invol(f, p):
        return all(f[(p, f[(p, u)])] == u and f[(p, u)] != u for u in Np[p])

    check("mu_p is a fixed-point-free involution of N_p, for every p",
          all(is_fpf_invol(mu, p) for p in N))
    check("beta_p: N_p -> N_p is a bijection and beta_{p'} = beta_p^{-1} (no involution used)",
          all(sorted(beta[(p, u)] for u in Np[p]) == sorted(Np[p]) and
              beta[(tw[p], beta[(p, u)])] == u for p in N for u in Np[p]))
    check("beta_{p'} = t beta_p t (uses the involution), hence nu~_p is an involution",
          all(beta[(tw[p], tw[u])] == tw[beta[(p, u)]] for p in N for u in Np[p]))
    check("nu~_p is a fixed-point-free involution of N_p, for every p",
          all(is_fpf_invol(nut, p) for p in N))
    check("mu_{p'} = t mu_p t and nu~_{p'} = t nu~_p t",
          all(mu[(tw[p], tw[u])] == tw[mu[(p, u)]] and nut[(tw[p], tw[u])] == tw[nut[(p, u)]]
              for p in N for u in Np[p]))
    check("{p, nu~_p(u)} ~ tau{p, u}  (tau{p,u} = {p', u'})",
          all(A[far[(p, nut[(p, u)])], far[(tw[p], tw[u])]] for p in N for u in Np[p]))
    check("cross identity: nu~_p(u) = u'  <=>  mu_u(p) = p'",
          all((nut[(p, u)] == tw[u]) == (mu[(u, p)] == tw[p]) for p in N for u in Np[p]))
    check("twin property: mu_p = t on N_p for every p",
          all(mu[(p, u)] == tw[u] for p in N for u in Np[p]))
    check("nu~_p = t on N_p for every p",
          all(nut[(p, u)] == tw[u] for p in N for u in Np[p]))

    ok_type, ok_meet, types = True, True, []
    for (p, u), y in far.items():
        ty = far[(tw[p], tw[u])]
        assert t[y] == ty
        com = list(nb[y] & nb[ty])
        assert len(com) == 2 and t[com[0]] == com[1] and a not in com
        ez = pair_of[com[0]]
        meet_i = bool(ez & {p, tw[p]})
        meet_j = bool(ez & {u, tw[u]})
        f1 = mu[(p, u)] == nut[(p, u)]
        f2 = mu[(u, p)] == nut[(u, p)]
        ok_meet &= (meet_i == f1) and (meet_j == f2)
        if f1:
            ok_meet &= far[(p, mu[(p, u)])] in com
        types.append(int(meet_i) + int(meet_j))
        ok_type &= int(meet_i) + int(meet_j) == int(f1) + int(f2)
    check("partner orbit meets star(p) iff mu_p(u) = nu~_p(u), at {p, mu_p(u)}", ok_meet)
    check("partner type M(O, O*) = [mu_p(u) = nu~_p(u)] + [mu_u(p) = nu~_u(p)]", ok_type)
    check("every partner has type 2", set(types) == {2})

    edges = sorted({frozenset({p, tw[p]}) for p in N}, key=min)
    eidx = {p: i for i, e in enumerate(edges) for p in e}
    bit = {(eidx[p], eidx[u]): int(mu[(p, u)] == tw[u]) for p in N for u in Np[p]}
    rows = [sum(1 - bit[(i, j)] for j in range(m) if j != i) for i in range(m)]
    check("row defect: #{j : a(i->j) = 0} != 1 for every i", 1 not in rows,
          vacuous=max(rows, default=0) == 0)

    # Section 3.  Edge regularity at every edge; at a it is the twin property.
    def m_x(x, y):
        return next(iter(nb[x] & nb[y]))

    def regular(x, y):
        c = m_x(x, y)
        return all(other_common(y, m_x(x, z), x) == m_x(y, other_common(y, z, x))
                   for z in nb[x] if z not in (y, c))

    nreg = sum(regular(x, y) for x in range(n) for y in nb[x])
    check(f"every directed edge is regular ({nreg} of {n * k})", nreg == n * k)
    check("edge {a, p} regular  <=>  mu_p = t on N_p, for every p in N(a)",
          all(regular(a, p) == all(mu[(p, u)] == tw[u] for u in Np[p]) for p in N))

    # Section 5.  The 42-vertex (here m(m-1)-vertex) quotient and the all-twin obstruction.
    orbs = sorted({frozenset({y, t[y]}) for y in pair_of}, key=min)
    rep = [min(o) for o in orbs]
    base = [frozenset(eidx[p] for p in pair_of[r]) for r in rep]
    no = len(orbs)
    Q = np.zeros((no, no), dtype=int)
    for i in range(no):
        for j in range(no):
            Q[i, j] = sum(A[rep[i], y] for y in orbs[j])
    mate = [next(j for j in range(no) if j != i and base[j] == base[i]) for i in range(no)]
    Mq = np.array([[len(base[i] & base[j]) for j in range(no)] for i in range(no)])
    I, J = np.eye(no, dtype=int), np.ones((no, no), dtype=int)
    check("Q symmetric, diagonal 0, (U): Q^2 + Q + M = (k-2) I + 4 J",
          (Q == Q.T).all() and (np.diag(Q) == 0).all() and
          (Q @ Q + Q + Mq == (k - 2) * I + 4 * J).all())
    check("(Ue): sum_{O' : v in e(O')} Q[O, O'] = 4 - 2 [v in e(O)]",
          all(sum(Q[i, j] for j in range(no) if v in base[j]) == 4 - 2 * (v in base[i])
              for i in range(no) for v in range(m)))
    check("twin => Q[O, mate O] = 2", all(Q[i, mate[i]] == 2 for i in range(no)))
    check("step 1: Q[O, O'] = 0 if e(O') meets e(O) and O' != mate O",
          all(Q[i, j] == 0 for i in range(no) for j in range(no)
              if Mq[i, j] and j != mate[i]))
    check("Q[O, O'] <= 1 for O' != mate O", all(Q[i, j] <= 1 for i in range(no)
                                               for j in range(no) if j != mate[i]))
    check("step 2 (from U at (O', mate O')): Q[O, O'] * Q[O, mate O'] = 0",
          all(Q[i, j] * Q[i, mate[j]] == 0 for i in range(no) for j in range(no)))
    s_vals = [Q[i, j] + Q[i, mate[j]] for i in range(no) for j in range(no)
              if not Mq[i, j] and j < mate[j]]
    n_disj = (m - 2) * (m - 3) // 2
    check(f"step 2 count: per row, {n_disj} disjoint edge-pairs carry total {k - 4}",
          all(sum(Q[i, j] for j in range(no) if not Mq[i, j]) == k - 4 for i in range(no)))
    sat = all(v == 1 for v in s_vals)
    print(f"  [info] saturation (every disjoint edge-pair carries exactly 1): {sat}; "
          f"needs k - 4 = {k - 4} equal to C(m-2, 2) = {n_disj}, true only for m = 2 or m = 7")
    q2 = Q @ Q
    check("step 3 input: Q[O, O'] = 1 and e(O), e(O') disjoint => (Q^2)[O, O'] = 3",
          all(q2[i, j] == 3 for i in range(no) for j in range(no)
              if Q[i, j] == 1 and not Mq[i, j]), vacuous=k - 4 == 0)
    check("step 4 input: |e(O) cap e(O')| = 1 => (Q^2)[O, O'] = 3",
          all(q2[i, j] == 3 for i in range(no) for j in range(no) if Mq[i, j] == 1),
          vacuous=m < 3)
    supp_ok = all(Q[i, w] * Q[w, j] == 0 for i in range(no) for j in range(no)
                  if Mq[i, j] == 1 for w in range(no) if base[w] & (base[i] | base[j]))
    check("step 4: common Q-neighbours of O, O' (one shared edge) lie over edge-pairs "
          "disjoint from e(O) cup e(O')", supp_ok, vacuous=m < 3)
    if m >= 4:
        clos = []
        for i in range(no):
            for j in range(no):
                if Q[i, j] != 1 or Mq[i, j]:
                    continue
                used = base[i] | base[j]
                for d in {base[w] for w in range(no) if not base[w] & used}:
                    ws = [w for w in range(no) if base[w] == d]
                    clos.append(any(Q[i, w] and Q[j, w] for w in ws))
        print(f"  [info] triangle closure (step 3) holds in {sum(clos)} of {len(clos)} "
              f"instances; it is forced only when m = 7")


if __name__ == "__main__":
    A9, t9 = z2pc.paley9()
    analyze("Paley(9)", A9, t9)
    A243, t243 = z2pc.bvls()
    analyze("BvLS(243)", A243, t243)
    if FAILS:
        print("FAILED:", FAILS)
        sys.exit(1)
    print("all checks passed")
