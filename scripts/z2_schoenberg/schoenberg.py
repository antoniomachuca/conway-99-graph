"""Schoenberg positivity on projected edge stars.  EXPLORED tool.

Prompt 33, tasks 1-2.  No solvers.  The exact part uses fractions.Fraction.

For a strongly regular graph with parameters (n, k, 1, 2) whose nontrivial
eigenvalues are integers r > 0 > s (true at (99, 14) and at (243, 22)), each
vertex x has a unit vector in each eigenspace E_theta, with inner products
    1        (x = y)
    alpha    (x adjacent to y)
    beta     (x at distance 2 from y).
For a root a, an edge e = {p, p'} of the matching induced on N(a), and
    S = star(p) + star(p'),   star(p) = {far vertex {p, u} : u in N(a), u not p, p'},
this module builds the Gram matrix of the 2(k-2) points of S after orthogonal
projection off span({a} + N(a)) and renormalisation.  The result depends only
on the star maps (mu_p, nu_tilde_p) and on fixed incidences; see
docs/hz2_paths/40_schoenberg_stars.md for the derivation.

Conventions: the twin t on N(a) is the matching mate inside N(a) (not an
involution of the whole graph).  nu_tilde_p(u) is defined by: the unique
neighbour of {p, u} in star(p') is {p', t(nu_tilde_p(u))}.
"""
import math
from fractions import Fraction


def srg_eigenspaces(n, k):
    """Exact spectral data for srg(n, k, 1, 2) with integral eigenvalues.

    Returns a list of dicts, one per nontrivial eigenspace, with Fraction
    entries.  The spectral idempotent is E = a I + b J + c A; alpha and beta
    are the normalised cosines (adjacent, distance 2).
    """
    disc = 4 * k - 7
    root = math.isqrt(disc)
    if root * root != disc:
        raise ValueError(f"eigenvalues not integral for k={k}")
    r = Fraction(-1 + root, 2)
    s = Fraction(-1 - root, 2)
    out = []
    for theta, other in ((r, s), (s, r)):
        # multiplicity: theta*f + other*g = -k (trace A = 0), f + g = n - 1
        mult = (Fraction(-k) - other * (n - 1)) / (theta - other)
        if mult.denominator != 1:
            raise ValueError("nonintegral multiplicity")
        c = 1 / (theta - other)
        a = -other / (theta - other)
        b = -(a + k * c) / n
        diag = a + b
        out.append({
            "theta": theta, "mult": int(mult), "a": a, "b": b, "c": c,
            "diag": diag, "alpha": (b + c) / diag, "beta": b / diag,
        })
    return out


def root_rank_data(spec, k):
    """Eigenvalues of the root Gram matrices and of C_N, exactly.

    C_R is the (k+1) x (k+1) cosine matrix of {a} + N(a); C_N its N(a) block.
    The matching on N(a) splits coordinates into twin-symmetric and
    twin-antisymmetric parts; see note 40.  Returns a dict of Fractions.
    """
    alpha, beta = spec["alpha"], spec["beta"]
    m = k // 2
    lam_minus = 1 - alpha                       # C_R and C_N, twin-antisym., mult. m
    lam_plus0 = 1 + alpha - 2 * beta            # edge-orthogonal, mult. m - 1
    lam_unif = 1 + alpha + beta * (k - 2)       # uniform on N(a)
    two_by_two_det = (1 + alpha + 2 * beta * (m - 1)) - alpha * alpha * k
    return {"lam_minus": lam_minus, "lam_plus0": lam_plus0,
            "lam_unif": lam_unif, "two_by_two_det": two_by_two_det,
            "m": m}


def projection_data(spec, k):
    """Coefficients of C_N^{-1} = A I + B P + C J and the projected norm.

    P is the twin permutation on N(a), J the all-ones matrix.  D is the
    squared norm of every projected far vector (before renormalisation),
    in units where the unprojected vectors have norm 1.
    """
    rr = root_rank_data(spec, k)
    lam_minus, lam_plus0, lam_unif = rr["lam_minus"], rr["lam_plus0"], rr["lam_unif"]
    amb, apb = 1 / lam_minus, 1 / lam_plus0
    A = (amb + apb) / 2
    B = (apb - amb) / 2
    C = (1 / lam_unif - apb) / k
    alpha, beta = spec["alpha"], spec["beta"]
    delta = alpha - beta
    # y_w = beta*1 + delta*1_Phi(w);  Qww = y_w^T C_N^{-1} y_w, |Phi| = 2,
    # Phi never contains a twin pair, so 1_Phi^T P 1_Phi = 0.
    qww = (k * beta * beta + 4 * beta * delta) / lam_unif \
        + delta * delta * (2 * A + 4 * C)
    return {"A": A, "B": B, "C": C, "lam_unif": lam_unif,
            "qww": qww, "D": 1 - qww}


def projected_cosine(spec, k, gamma, inter, inter_t):
    """One renormalised projected inner product, exactly.

    gamma is the unprojected cosine (1, alpha or beta); inter = |Phi & Psi|,
    inter_t = |Phi & t(Psi)| for the two far vertices' N(a)-neighbour pairs.
    """
    pd = projection_data(spec, k)
    alpha, beta = spec["alpha"], spec["beta"]
    delta = alpha - beta
    q = (k * beta * beta + 4 * beta * delta) / pd["lam_unif"] \
        + delta * delta * (pd["A"] * inter + pd["B"] * inter_t + 4 * pd["C"])
    return (gamma - q) / pd["D"]


# ---------------------------------------------------------------- graph side

class LocalStar:
    """N(a), its matching, the far vertices, and the stars of one edge."""

    def __init__(self, adj, a):
        self.adj, self.a = adj, a
        n = len(adj)
        self.N = sorted(adj[a])
        self.twin = {}
        for p in self.N:
            mates = [q for q in self.N if q != p and q in adj[p]]
            if len(mates) != 1:
                raise ValueError(f"N(a) not a matching at a={a}, p={p}")
            self.twin[p] = mates[0]
        self.edges = []
        seen = set()
        for p in self.N:
            if p not in seen:
                q = self.twin[p]
                self.edges.append((p, q))
                seen.add(p)
                seen.add(q)
        nset = set(self.N)
        self.far = [w for w in range(n) if w != a and w not in nset]
        self.by_pair = {}
        for w in self.far:
            pair = frozenset(adj[w] & nset)
            if len(pair) != 2:
                raise ValueError(f"far vertex {w} has {len(pair)} neighbours in N(a)")
            self.by_pair[pair] = w

    def far_vertex(self, p, u):
        return self.by_pair[frozenset((p, u))]

    def star(self, edge):
        """(S, mu_side, nu_tilde, checks) for e = (p, p').

        S is a list of (side, u, vertex): side 0 for star(p), 1 for star(p').
        mu_side[side] maps u -> v with {side, u} ~ {side, v} inside one star;
        nu_tilde maps u -> nu with {p, u} ~ {p', t(nu)} across the two stars.
        """
        p, pp = edge
        D = [u for u in self.N if u != p and u != pp]
        sides = (p, pp)
        S = []
        for side in (0, 1):
            for u in D:
                S.append((side, u, self.far_vertex(sides[side], u)))
        pos = {vtx: i for i, (_, _, vtx) in enumerate(S)}
        mu_side, nu_tilde = {}, {}
        for side in (0, 1):
            here = [(u, vtx) for (sd, u, vtx) in S if sd == side]
            mu = {}
            for u, vtx in here:
                nbrs = [x for (uu, x) in here if x != vtx and x in self.adj[vtx]]
                if len(nbrs) != 1:
                    raise ValueError("star vertex without exactly one in-star neighbour")
                v_of = {x: uu for (uu, x) in here}
                mu[u] = v_of[nbrs[0]]
            mu_side[side] = mu
        cross = [(u, vtx) for (sd, u, vtx) in S if sd == 1]
        v_of_cross = {x: uu for (uu, x) in cross}
        for u in D:
            w = self.far_vertex(p, u)
            nbrs = [x for (_, x) in cross if x in self.adj[w]]
            if len(nbrs) != 1:
                raise ValueError("star vertex without exactly one cross neighbour")
            nu_tilde[u] = self.twin[v_of_cross[nbrs[0]]]
        checks = {
            # mu_{p'} must be t mu_p t; nu_tilde must be an involution
            "mu_conj": all(mu_side[1][u] == self.twin[mu_side[0][self.twin[u]]]
                           for u in D),
            "nu_involution": all(nu_tilde[nu_tilde[u]] == u and nu_tilde[u] != u
                                 for u in D),
            "mu_involution": all(mu_side[0][mu_side[0][u]] == u
                                 and mu_side[0][u] != u for u in D),
        }
        return S, mu_side, nu_tilde, checks, pos


def reduced_mu_side(loc, mu_side):
    """mu at both sides from mu_p alone: side 1 is t mu_p t.

    This uses the involution of the hZ2 setting (or a twin involution of a
    control graph at its fixed root).  Without such an involution mu_{p'}
    is independent data; see note 40.
    """
    mu0 = mu_side[0]
    conj = {u: loc.twin[mu0[loc.twin[u]]] for u in mu0}
    return {0: mu0, 1: conj}


def derived_adjacent(loc, S, mu_side, nu_tilde, i, j):
    """Adjacency of S[i], S[j] as the star maps predict it (no graph lookup)."""
    (si, u, _), (sj, v, _) = S[i], S[j]
    if si == sj:
        return v == mu_side[si][u]
    if si == 0:
        return v == loc.twin[nu_tilde[u]]
    return u == loc.twin[nu_tilde[v]]


def _gram_from_phis(k, twin, phis, adjacent, spec, exact=True):
    """Projected renormalised Gram from Phi sets and an adjacency predicate."""
    pd = projection_data(spec, k)
    alpha, beta = spec["alpha"], spec["beta"]
    delta = alpha - beta
    base = (k * beta * beta + 4 * beta * delta) / pd["lam_unif"] \
        + delta * delta * 4 * pd["C"]
    conv = (lambda x: x) if exact else float
    size = len(phis)
    G = [[None] * size for _ in range(size)]
    for i in range(size):
        for j in range(size):
            if i == j:
                G[i][j] = conv(1)
                continue
            inter = len(phis[i] & phis[j])
            inter_t = len(phis[i] & {twin[x] for x in phis[j]})
            gamma = alpha if adjacent(i, j) else beta
            q = base + delta * delta * (pd["A"] * inter + pd["B"] * inter_t)
            G[i][j] = conv((gamma - q) / pd["D"])
    return G


def formula_gram(loc, edge, S, mu_side, nu_tilde, spec, exact=True):
    """The renormalised projected Gram matrix of S, from the star maps only.

    exact=True gives a matrix of Fractions; otherwise floats.
    """
    phis = [{edge[si], u} for (si, u, _) in S]
    return _gram_from_phis(
        len(loc.N), loc.twin, phis,
        lambda i, j: derived_adjacent(loc, S, mu_side, nu_tilde, i, j),
        spec, exact=exact)


def formula_gram_maps(k, twin, edge, D, mu_p, nu_tilde, spec, exact=True):
    """G_S from (mu_p, nu_tilde_p) alone, for a hypothetical star (no graph).

    Points are labelled 0..k-1 as in the block labelling, twin[x] is the
    matching mate, edge = (p, p'), D the points off the edge.  mu_{p'} is
    the conjugate t mu_p t (the involution setting of note 40).  The order
    of S is star(p) first, then star(p'), each in the order of D.
    Returns (S, G) with S a list of (side, u).
    """
    p, pp = edge
    mu_pp = {u: twin[mu_p[twin[u]]] for u in D}
    S = [(0, u) for u in D] + [(1, u) for u in D]

    def adjacent(i, j):
        (si, u), (sj, v) = S[i], S[j]
        if si == sj:
            return v == (mu_p if si == 0 else mu_pp)[u]
        if si == 0:
            return v == twin[nu_tilde[u]]
        return u == twin[nu_tilde[v]]

    phis = [{edge[si], u} for (si, u) in S]
    return S, _gram_from_phis(k, twin, phis, adjacent, spec, exact=exact)


def gegenbauer_matrix_exact(G, nprime, t):
    """Exact Fraction matrix G_t^{(nprime)}(G), G_t normalised to 1 at 1."""
    from fractions import Fraction as Fr
    lam = Fr(nprime - 2, 2)
    size = len(G)

    if t == 0:
        return [[Fr(1)] * size for _ in range(size)]
    c_prev = [[Fr(1)] * size for _ in range(size)]
    c_cur = [[2 * lam * G[i][j] for j in range(size)] for i in range(size)]
    v_prev, v_cur = Fr(1), 2 * lam
    if t == 1:
        return [[c_cur[i][j] / v_cur for j in range(size)] for i in range(size)]
    for tt in range(2, t + 1):
        ct = [[(2 * (tt + lam - 1) * G[i][j] * c_cur[i][j]
                - (tt + 2 * lam - 2) * c_prev[i][j]) / tt
               for j in range(size)] for i in range(size)]
        vt = (2 * (tt + lam - 1) * v_cur - (tt + 2 * lam - 2) * v_prev) / tt
        c_prev, c_cur = c_cur, ct
        v_prev, v_cur = v_cur, vt
    return [[c_cur[i][j] / v_cur for j in range(size)] for i in range(size)]


def quad_form_exact(M, v):
    """v^T M v exactly, for integer (or Fraction) v and Fraction M."""
    from fractions import Fraction as Fr
    total = Fr(0)
    for i, vi in enumerate(v):
        if vi == 0:
            continue
        row = M[i]
        s = Fr(0)
        for j, vj in enumerate(v):
            if vj != 0:
                s += row[j] * vj
        total += vi * s
    return total


def gegenbauer_matrix_float(G, nprime, t):
    """Float matrix G_t^{(nprime)}(G), entrywise, normalised to 1 at 1."""
    import numpy as np
    X = np.asarray(G, dtype=float)
    lam = (nprime - 2) / 2.0
    if t == 0:
        return np.ones_like(X)
    c_prev = np.ones_like(X)
    c_cur = 2.0 * lam * X
    v_prev, v_cur = 1.0, 2.0 * lam
    if t == 1:
        return c_cur / v_cur
    for tt in range(2, t + 1):
        ct = (2.0 * (tt + lam - 1.0) * X * c_cur
              - (tt + 2.0 * lam - 2.0) * c_prev) / tt
        vt = (2.0 * (tt + lam - 1.0) * v_cur
              - (tt + 2.0 * lam - 2.0) * v_prev) / tt
        c_prev, c_cur = c_cur, ct
        v_prev, v_cur = v_cur, vt
    return c_cur / v_cur


def gegenbauer_min_eigs(G, nprime, tmax=10):
    """Float: smallest eigenvalue of G_t^{(nprime)}(G) entrywise, t = 1..tmax.

    G_t is the Gegenbauer polynomial C_t^{((n-2)/2)} normalised to 1 at 1,
    so G_1(x) = x.  Returns a list indexed from t = 1.
    """
    import numpy as np
    X = np.asarray(G, dtype=float)
    lam = (nprime - 2) / 2.0
    out = []
    c_prev = np.ones_like(X)          # C_0
    c_cur = 2.0 * lam * X             # C_1
    val_prev, val_cur = 1.0, 2.0 * lam
    for t in range(1, tmax + 1):
        if t == 1:
            ct, vt = c_cur, val_cur
        else:
            ct = (2.0 * (t + lam - 1.0) * X * c_cur
                  - (t + 2.0 * lam - 2.0) * c_prev) / t
            vt = (2.0 * (t + lam - 1.0) * val_cur
                  - (t + 2.0 * lam - 2.0) * val_prev) / t
            c_prev, c_cur = c_cur, ct
            val_prev, val_cur = val_cur, vt
        out.append(float(np.linalg.eigvalsh(ct / vt)[0]))
    return out
