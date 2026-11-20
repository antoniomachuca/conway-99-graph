"""Independent re-check of the Theorem P' certificate (three kind-2 edge-pairs at edge 0).  EXPLORED.

  python3 -I q0_deg3_recheck.py

Shares no code with q0_tlocal_gf2.py.  Anchor point 0, Y = points 2..13, W = the 60 far
vertices avoiding edge 0, T = (1, 2, 3), P_T = 2..7; the edge-pairs {0,1}, {0,2}, {0,3} are
kind 2, so (S1, sB_zero_K2) every v in W has N_s(v) = 1 - [s in base v] for s in T, and
mu_0 = nu~_0 = twin on P_T.  The certificate of docs/hz2_paths/14 is the sum of
  * the 27 orbit rows of the orbits outside E3            (RHS 1 each),
  * the 12 Step A rows #{v : Phi(v) = {z, w}} = 1, z, w in different edges of T,
  * the 12 Step B rows #{v : 2s in v, x in Phi(v)} = 2, s in T, x in E_r, r in T \\ {s}.
For every orbit and every T-local pattern allowed by saturation the summed coefficient must
be even; the summed right-hand side is 27 + 12 + 24 = 63.
"""
import itertools

tw = lambda z: z ^ 1
T = (1, 2, 3)
PT = [z for s in T for z in (2 * s, 2 * s + 1)]
Y = range(2, 14)
W = [frozenset(p) for p in itertools.combinations(Y, 2) if p[0] // 2 != p[1] // 2]
assert len(W) == 60
orbits = sorted({min(v, frozenset(map(tw, v)), key=sorted) for v in W}, key=sorted)
assert len(orbits) == 30


def edges(S):
    return {z // 2 for z in S}


E3 = [v for v in orbits if len(edges(v) & set(T)) == 2 and len({z % 2 for z in v}) == 1]
assert len(E3) == 3
cross = [frozenset(p) for p in itertools.combinations(PT, 2) if p[0] // 2 != p[1] // 2]
assert len(cross) == 12
stepB = [(2 * s, x) for s in T for r in T if r != s for x in (2 * r, 2 * r + 1)]
assert len(stepB) == 12


def patterns(v):
    """(Phi(v) & P_T, Psi(v) & P_T) with exactly one letter per edge of T outside base(v)."""
    bv = edges(v)
    per_edge = []
    for s in T:
        if s in bv:
            per_edge.append([(frozenset(), frozenset())])
        else:
            pts = (2 * s, 2 * s + 1)
            per_edge.append([(frozenset([z]), frozenset()) for z in pts] +
                            [(frozenset(), frozenset([z])) for z in pts])
    for choice in itertools.product(*per_edge):
        A = frozenset().union(*(c[0] for c in choice))
        B = frozenset().union(*(c[1] for c in choice))
        if len(A) <= 2 and len(B) <= 2:
            yield A, B


def coeff(v, A, B):
    """Summed coefficient of the option (v; A, B) in the 51 certificate rows."""
    tv = frozenset(map(tw, v))
    c = int(v not in E3)                                    # orbit row
    for u, Au in ((v, A), (tv, frozenset(map(tw, B)))):     # both vertices of the orbit
        c += sum(1 for S in cross if Au == S)               # Step A rows
        c += sum(1 for a, x in stepB if a in u and x in Au)  # Step B rows
    return c


nopt = 0
for v in orbits:
    for A, B in patterns(v):
        nopt += 1
        assert coeff(v, A, B) % 2 == 0, (sorted(v), sorted(A), sorted(B))
rhs = 27 * 1 + 12 * 1 + 12 * 2
print(f"options checked: {nopt}; every summed coefficient is even; summed RHS = {rhs} "
      f"(odd: {rhs % 2 == 1})")
