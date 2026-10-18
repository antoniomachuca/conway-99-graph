"""Positive-control checks for the twin analysis of hZ2 (docs/hZ2_twin.md, Track C).

Separate from scripts/z2_bvls_positive_control.py (owned by the verifier track); the two graph
constructions are imported from there unchanged.  For Paley(9) = srg(9, 4, 1, 2) and the
Berlekamp-van Lint-Seidel graph srg(243, 22, 1, 2), each with the involution x -> -x fixing only
0, this script recomputes from the adjacency matrix alone:

  * the star involutions mu_p and nu~_p = t o beta_p (beta_p: star(p) -> star(p'));
  * the identities claimed k-independent in docs/hZ2_twin.md section 2-4;
  * edge regularity (section 5) at EVERY edge of the graph, not only at the fixed vertex;
  * the abelian-Cayley fact of section 6 (s ~ -s, i.e. 2s in S, at the fixed vertex 0).

Both controls satisfy the twin property, so every statement of the form "if not twin then ..."
is checked only vacuously here.  The script prints which checks are vacuous.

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
        c = len(nb[x] & nb[y])
        assert c == (1 if A[x, y] else 2), "not lambda = 1, mu = 2"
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
    # For x -> -x on an abelian group this is "s ~ -s", i.e. 2s in S (section 6 of the doc).
    check("t swaps the ends of every matching edge of N(a) (alpha_1 = k at a)",
          all(A[p, tw[p]] and tw[p] in nb[a] and tw[p] != p for p in N))
    Np = {p: [u for u in N if u != p and u != tw[p]] for p in N}
    far = {}
    for p in N:
        for u in Np[p]:
            far[(p, u)] = other_common(p, u, a)
    assert len(set(far.values())) == len(N) * (len(N) - 2) // 2
    pair_of = {}
    for (p, u), y in far.items():
        pair_of.setdefault(y, set()).update({p, u})
    assert all(len(s) == 2 for s in pair_of.values())

    # mu_p: {p,u} ~ {p, mu_p(u)};  beta_p: {p,u} ~ {p', beta_p(u)};  nu~_p = t o beta_p.
    mu, beta, nut = {}, {}, {}
    for p in N:
        for u in Np[p]:
            y = far[(p, u)]
            s1 = [v for v in Np[p] if A[y, far[(p, v)]]]
            s2 = [w for w in Np[tw[p]] if A[y, far[(tw[p], w)]]]
            assert len(s1) == 1 and len(s2) == 1, "c-count c_y(p) = c_y(p') = 1 fails"
            mu[(p, u)] = s1[0]
            beta[(p, u)] = s2[0]
            nut[(p, u)] = tw[s2[0]]

    def is_fpf_invol(f, p):
        return all(f[(p, f[(p, u)])] == u and f[(p, u)] != u for u in Np[p])

    check("mu_p is a fixed-point-free involution of N_p, for every p",
          all(is_fpf_invol(mu, p) for p in N))
    check("nu~_p is a fixed-point-free involution of N_p, for every p",
          all(is_fpf_invol(nut, p) for p in N))
    check("mu_{p'} = t mu_p t and nu~_{p'} = t nu~_p t",
          all(mu[(tw[p], tw[u])] == tw[mu[(p, u)]] and nut[(tw[p], tw[u])] == tw[nut[(p, u)]]
              for p in N for u in Np[p]))
    check("{p, nu~_p(u)} ~ tau{p, u}  (tau{p,u} = {p', u'})",
          all(A[far[(p, nut[(p, u)])], far[(tw[p], tw[u])]] for p in N for u in Np[p]))
    check("cross identity: nu~_p(u) = u'  <=>  mu_u(p) = p'",
          all((nut[(p, u)] == tw[u]) == (mu[(u, p)] == tw[p]) for p in N for u in Np[p]))

    # twin bits a(i -> j): {p, u} ~ {p, u'} for p in E_i, u in E_j
    twin_bits = [(mu[(p, u)] == tw[u]) for p in N for u in Np[p]]
    check(f"all twin bits are 1 (A = m(m-1) = {m * (m - 1)})", all(twin_bits))

    # partner of y = {p, u}: common neighbours of y and tau y
    ok_type, ok_meet = True, True
    types = []
    for (p, u), y in far.items():
        ty = far[(tw[p], tw[u])]
        assert t[y] == ty
        com = [w for w in nb[y] & nb[ty]]
        assert len(com) == 2 and t[com[0]] == com[1] and a not in com
        z = com[0]
        ez = {q for q in pair_of[z]}
        meet_i = bool(ez & {p, tw[p]})
        meet_j = bool(ez & {u, tw[u]})
        f1 = mu[(p, u)] == nut[(p, u)]
        f2 = mu[(u, p)] == nut[(u, p)]
        ok_meet &= (meet_i == f1) and (meet_j == f2)
        if f1:
            ok_meet &= any(w == far[(p, mu[(p, u)])] for w in com)
        types.append(int(meet_i) + int(meet_j))
        ok_type &= (int(meet_i) + int(meet_j) == int(f1) + int(f2))
    check("partner orbit meets star(p) iff mu_p(u) = nu~_p(u), at {p, mu_p(u)}", ok_meet)
    check("partner type M(O, O*) = [mu_p(u) = nu~_p(u)] + [mu_u(p) = nu~_u(p)]", ok_type)
    check("every partner has type 2", set(types) == {2})

    # row / column defect lemmas: #{j : a(i->j) = 0} != 1 and #{i : a(i->j) = 0} != 1
    edge_of = {}
    for p in N:
        edge_of.setdefault(frozenset({p, tw[p]}), None)
    edges = list(edge_of)
    eidx = {p: next(i for i, e in enumerate(edges) if p in e) for p in N}
    bit = {}
    for p in N:
        for u in Np[p]:
            bit[(eidx[p], eidx[u])] = int(mu[(p, u)] == tw[u])
    rows = [sum(1 - bit[(i, j)] for j in range(m) if j != i) for i in range(m)]
    cols = [sum(1 - bit[(i, j)] for i in range(m) if i != j) for j in range(m)]
    check("row defect: #{j : a(i->j) = 0} != 1 for every i", 1 not in rows, vacuous=max(rows) == 0)
    check("column defect: #{i : a(i->j) = 0} != 1 for every j", 1 not in cols,
          vacuous=max(cols) == 0)
    check("a(i->j) = 0 => mu_p maps E_j into non-twin edges E_k (k != j) of the same row",
          all(bit[(eidx[p], eidx[mu[(p, u)]])] == 0 and eidx[mu[(p, u)]] != eidx[u]
              for p in N for u in Np[p] if bit[(eidx[p], eidx[u])] == 0),
          vacuous=all(v == 1 for v in bit.values()))

    # local consequences of c-counts and lambda = 1 (section 4 of the doc)
    cnt_ok, tri_ok = True, True
    for p in N:
        for u in Np[p]:
            for v in N:
                if v in (p, tw[p], u, tw[u]):
                    continue
                s = (int(mu[(p, u)] == v) + int(mu[(u, p)] == v) + int(nut[(p, u)] == tw[v]) +
                     int(nut[(u, p)] == tw[v]))
                cnt_ok &= s <= 2
                if mu[(p, u)] == v and mu[(u, p)] == v:
                    tri_ok &= mu[(v, p)] != u
    check("C_count: [mu_p(u)=v]+[mu_u(p)=v]+[nu~_p(u)=v']+[nu~_u(p)=v'] <= 2", cnt_ok)
    check("C_tri: mu_p(u) = mu_u(p) = v  =>  mu_v(p) != u", tri_ok)
    check("commutation: mu_p nu~_p = nu~_p mu_p for every p (edge pp' regular)",
          all(mu[(p, nut[(p, u)])] == nut[(p, mu[(p, u)])] for p in N for u in Np[p]))

    # edge regularity at every edge of the graph (involution-free notion)
    def m_x(x, y):
        return next(iter(nb[x] & nb[y]))   # the matching partner of y in N(x) (lambda = 1)

    reg_all, reg_sym = True, True
    nreg = 0
    for x in range(n):
        for y in nb[x]:
            c = next(iter(nb[x] & nb[y]))
            dom = [z for z in nb[x] if z not in (y, c)]

            def phi(z):
                return other_common(y, z, x)
            r = all(phi(m_x(x, z)) == m_x(y, phi(z)) for z in dom)
            reg_all &= r
            nreg += r
    check(f"every edge is regular (phi_xy intertwines the local matchings); "
          f"{nreg} of {n * k} directed edges", reg_all)
    check("edge {a,p} regular  <=>  mu_p = t on N_p (here both true)",
          all(mu[(p, u)] == tw[u] for p in N for u in Np[p]))
    return a, N, tw


if __name__ == "__main__":
    A9, t9 = z2pc.paley9()
    analyze("Paley(9)", A9, t9)
    A243, t243 = z2pc.bvls()
    analyze("BvLS(243)", A243, t243)
    if FAILS:
        print("FAILED:", FAILS)
        sys.exit(1)
    print("all checks passed")
