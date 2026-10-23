"""T-local GF(2) certificate search at an anchor edge (q0 search).  EXPLORED.

  python3 -I q0_tlocal_gf2.py MODE

Anchor: point p = 0 of edge 0 (p' = 1), Y = points 2..13, W = the 60 far vertices
avoiding edge 0, T = (1, 2, 3) (edges), P_T = points 2..7.  The edges in SAT are assumed
to carry kind-2 bases {0, s}; for them mu_0 = nu~_0 = twin on E_s and, by S1 and
sB_zero_K2, N_s(v) = 1 - [s in base v] for every v in W.  Edges of T not in SAT are free:
their star values (mu_0, nu~_0 on E_s) range over all cases.

Option of an orbit o = {v, tv} (rep v): the T-local pattern (Phi(v) & P_T, Psi(v) & P_T).
Rows (each an identity of every flip84-invariant Conway residual, k-general unless
marked; RHS from the case data):
  R0  one pattern per orbit;
  R1  Step A on 2-sets S of P_T:  #{v : Phi(v) = S} = 1 - [S is a mu_0-pair];
  R2  Step B on P_T:  #{v : a in v, x in Phi(v)} = 2 - [mu_0 x = a] - [nu_0 x = a'];
  R3  B':  #{v ni a : a in Phi(v)} = 1 - [nu_0 a = a'],  #{v ni a : a' in Phi(v)} = 1 - [mu_0 a = a'];
  R4  C4 on P_T:  #{v : u in Phi(v), w in Psi(v)} as in docs/hz2_paths/14 (mu = 2 for
      {0,u}, {1,w}, lambda = 1 when adjacent);
  R5  (k = 14) for each free edge s of T:  sum over orbits of r_s(o) = 30, with
      r_s(v) = [s in base v] + N_s(v)  (sum_v N_s(v) = 4 * 10, sum_v [s in base v] = 20).
MODE: "sat3" (T fully kind-2; must reproduce Theorem P'), "sat2" (edges 1, 2 kind-2,
edge 3 free, all cases), "sat2only" (T = (1, 2) only, no edge 3 rows).
"""
import itertools
import sys

MODE = sys.argv[1] if len(sys.argv) > 1 else "sat2"
tw = lambda z: z ^ 1
T = (1, 2) if MODE == "sat2only" else (1, 2, 3)
SAT = {"sat3": (1, 2, 3), "sat2": (1, 2), "sat2only": (1, 2)}[MODE]
FREE = [s for s in T if s not in SAT]
PT = [z for s in T for z in (2 * s, 2 * s + 1)]
Y = list(range(2, 14))
W = [frozenset(p) for p in itertools.combinations(Y, 2) if p[0] // 2 != p[1] // 2]
ORB = [v for v in W if min(v) % 2 == 0]          # representatives
assert len(ORB) == 30
tv = lambda v: frozenset(tw(z) for z in v)
OUT = [z for z in Y if z not in PT]


def subsets(n):
    return [frozenset(c) for r in range(n + 1) for c in itertools.combinations(PT, r)]


SUB2 = subsets(2)


def patterns(v):
    """T-local patterns (A, B) = (Phi(v) & P_T, Psi(v) & P_T) allowed by saturation."""
    bv = {z // 2 for z in v}
    out = []
    for A in SUB2:
        for B in SUB2:
            good = True
            for s in SAT:
                n = sum(1 for z in (2 * s, 2 * s + 1) if z in A) + \
                    sum(1 for z in (2 * s, 2 * s + 1) if z in B)
                if (s in bv and n != 0) or (s not in bv and n != 1):
                    good = False
                    break
            if good:
                out.append((A, B))
    return out


def vterms(v, A, B):
    """(own, Phi&P_T, Psi&P_T) for v and for tv."""
    return [(v, A, B), (tv(v), frozenset(map(tw, B)), frozenset(map(tw, A)))]


def build_cases():
    """All values of (mu_0, nu_0) on the free edges, as dicts on P_T points.
    Images are points of Y; values outside P_T are kept as labels of OUT."""
    if not FREE:
        yield {}, {}
        return
    assert len(FREE) == 1
    s = FREE[0]
    e, o = 2 * s, 2 * s + 1
    opts = [(o, e)] + [(x, y) for x in OUT for y in OUT if x != y]
    for me, mo in opts:
        for ne, no_ in opts:
            yield {e: me, o: mo}, {e: ne, o: no_}


def mu0(z, MU):
    if z // 2 in SAT:
        return tw(z)
    return MU[z]


def nu0(z, NU):
    if z // 2 in SAT:
        return tw(z)
    return NU[z]


def solve(MU, NU):
    VARS = []
    vidx = {}
    for oi, v in enumerate(ORB):
        for pat in patterns(v):
            if any(len(Aa) == 2 and (lambda S: mu0(min(S), MU) == max(S))(Aa)
                   for Aa in (pat[0],)):
                continue          # Phi(v) is never a mu_0-pair (Step A)
            # Psi(v) = t Phi(tv) is never a mu_1-pair, mu_1 = t mu_0 t
            Bt = frozenset(map(tw, pat[1]))
            if len(Bt) == 2 and mu0(min(Bt), MU) == max(Bt):
                continue
            vidx[(oi, pat)] = len(VARS)
            VARS.append((oi, v, pat))
    rows = []

    def add(fn, rhs, tag):
        vec = 0
        for j, (oi, v, (A, B)) in enumerate(VARS):
            val = sum(fn(u, Au, Bu) for (u, Au, Bu) in vterms(v, A, B))
            if val & 1:
                vec |= 1 << j
        rows.append((vec, rhs & 1, tag))

    for oi in range(len(ORB)):
        vec = 0
        for j, (o2, v, pat) in enumerate(VARS):
            if o2 == oi:
                vec |= 1 << j
        rows.append((vec, 1, "R0"))
    for S in itertools.combinations(PT, 2):
        Sf = frozenset(S)
        rhs = 1 - int(mu0(S[0], MU) == S[1])
        add(lambda u, Au, Bu, Sf=Sf: int(Au == Sf), rhs, "R1")
    for a in PT:
        for x in PT:
            if a // 2 == x // 2:
                continue
            rhs = 2 - int(mu0(x, MU) == a) - int(nu0(x, NU) == tw(a))
            add(lambda u, Au, Bu, a=a, x=x: int(a in u and x in Au), rhs, "R2")
        add(lambda u, Au, Bu, a=a: int(a in u and a in Au), 1 - int(nu0(a, NU) == tw(a)), "R3")
        add(lambda u, Au, Bu, a=a: int(a in u and tw(a) in Au), 1 - int(mu0(a, MU) == tw(a)), "R3")
    beta = lambda z: tw(nu0(z, NU))                      # beta_0
    binv = lambda w: nu0(tw(w), NU)                      # beta_0^{-1}
    mu1 = lambda w: tw(mu0(tw(w), MU))                   # mu_1 = t mu_0 t
    for u in PT:
        for w in PT:
            if w == tw(u):
                # {0,u}, {1,u'} = t{0,u}: common neighbours = the partner orbit, in W or not
                rhs = 2 - 2 * int(mu0(u, MU) == nu0(u, NU))
            elif w == beta(u):
                rhs = 1 - int(u == w)
            else:
                rhs = 2 - int(u == w) - int(mu0(u, MU) == binv(w)) - int(beta(u) == mu1(w))
            add(lambda uu, Au, Bu, u=u, w=w: int(u in Au and w in Bu), rhs, "R4")
    for s in FREE:
        Es = (2 * s, 2 * s + 1)
        # one orbit term: r_s(o) = [s in base v] + N_s(v); summed over orbits = 30.
        vec = 0
        for j, (oi, v, (A, B)) in enumerate(VARS):
            r = int(s in {z // 2 for z in v}) + sum(1 for z in Es if z in A) + \
                sum(1 for z in Es if z in B)
            if r & 1:
                vec |= 1 << j
        rows.append((vec, 30 & 1, "R5"))
    # GF(2) elimination with row tracking
    piv = {}
    for ri, (vec, rhs, tag) in enumerate(rows):
        cur, cr, comb = vec, rhs, 1 << ri
        while cur:
            pbit = cur & -cur
            if pbit in piv:
                pv, prh, pc = piv[pbit]
                cur ^= pv
                cr ^= prh
                comb ^= pc
            else:
                piv[pbit] = (cur, cr, comb)
                break
        if cur == 0 and cr == 1:
            used = [rows[i][2] for i in range(len(rows)) if comb >> i & 1]
            return len(VARS), len(rows), "INCONSISTENT", used
    return len(VARS), len(rows), "consistent", None


from collections import Counter


def out_group():
    """Matching-preserving permutations of OUT (edges 4, 5, 6 with flips), order 48."""
    edges = sorted({z // 2 for z in OUT})
    for perm in itertools.permutations(edges):
        for flips in itertools.product((0, 1), repeat=len(edges)):
            g = {}
            for e, f, pe in zip(edges, flips, perm):
                g[2 * e] = 2 * pe + f
                g[2 * e + 1] = 2 * pe + (1 - f)
            yield g


GROUP = list(out_group())


def canon(MU, NU):
    best = None
    for g in GROUP:
        key = tuple(g.get(MU[z], MU[z]) for z in sorted(MU)) + \
              tuple(g.get(NU[z], NU[z]) for z in sorted(NU))
        if best is None or key < best:
            best = key
    return best


if __name__ == "__main__":
    res = Counter()
    example = {}
    seen = {}
    for MU, NU in build_cases():
        ck = canon(MU, NU) if FREE else ()
        if ck in seen:
            res[seen[ck]] += 1
            continue
        nv, nr, verdict, used = solve(MU, NU)
        key = (verdict, int(MU.get(6, 7) == 7) if FREE else -1, int(NU.get(6, 7) == 7) if FREE else -1)
        seen[ck] = key
        res[key] += 1
        print("class", ck, verdict, flush=True)
        if key not in example:
            example[key] = (MU, NU, nv, nr, Counter(used) if used else None)
    print("MODE", MODE, "T", T, "SAT", SAT)
    for key, n in sorted(res.items()):
        print(" ", key, n, "example", example[key])
