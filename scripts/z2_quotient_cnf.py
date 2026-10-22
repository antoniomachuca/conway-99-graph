"""CNF encoding of `Z2Quotient.QuotientSystem` (Conway/Z2Quotient.lean) for a probe.

hZ2 follows from the nonexistence of a quotient system (`noInvolution_of_noQuotient`,
PROVED (choice-free)).  This script writes that system as a CNF so that a solver can look
for a solution.  It is a Python encoder, not the Lean export: a solver verdict on its
output is EXPLORED.  A certified route needs a Lean-exported CNF with a soundness proof.

Encoding (Q = 2P + B, S = B * (2s - 1), one variable per unordered pair o < w):
  P(o, w)  Q(o, w) = 2      exactly one per row
  B(o, w)  Q(o, w) = 1      exactly k - 4 per row, never together with P
  s(o, w)  sign of S(o, w)  meaningful only where B(o, w)
For k = 14 these rows give `Q_row` (12) and the diagonal of (U) and (S).  The other parts:
  (Ue)  for every o, v: sum_{w : v in e(w)} B(o, w) = 4 - 2 E(v, o) - 2 [p(o) has v]
  (So)  for every o, i: #{w : g_i(w) S(o, w) = +1} = half of the (Ue) count for v = i
  (U)   for o != o': c + 2 B(o', p(o)) + 2 B(o, p(o')) = 4 - Mq(o, o') - Q(o, o'),
        c = #{w : B(o, w) B(w, o')}
  (S)   for o != o': c - 2 n + S(o, o') = -G(o, o'),
        n = #{w : B(o, w) B(w, o'), s(o, w) != s(w, o')}
The constants are written for general k (degree of the srg(v, k, 1, 2)), so the same encoder
is checked on Paley(9) (k = 4) and BvLS(243) (k = 22): their actual quotients must satisfy
every clause.  The Conway data (k = 14) are rebuilt from the Lean tables `nePairs` and
`repTab`.

Usage:
  python3 -I scripts/z2_quotient_cnf.py selftest
  python3 -I scripts/z2_quotient_cnf.py encode OUT.cnf
  python3 -I scripts/z2_quotient_cnf.py check OUT.cnf MODEL   (solver output with v lines)
"""
import itertools
import json
import os
import sys

# Lean tables (Conway/Z84Subconstituent.lean nePairs, Conway/Z2Quotient.lean repTab).
NE_PAIRS = [(a, b) for a in range(14) for b in range(14) if a < b and a // 2 != b // 2]
REP_TAB = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
           44, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81]


def conway_data():
    assert len(NE_PAIRS) == 84 and len(REP_TAB) == 42
    reps = [NE_PAIRS[r] for r in REP_TAB]
    m, no = 7, 42
    E = [[int(p // 2 == v or q // 2 == v) for (p, q) in reps] for v in range(m)]
    g = [[int(2 * i in pq) - int(2 * i + 1 in pq) for pq in reps] for i in range(m)]
    return finish(14, m, no, E, g)


def finish(k, m, no, E, g):
    Mq = [[sum(E[v][a] * E[v][b] for v in range(m)) for b in range(no)] for a in range(no)]
    G = [[sum(g[i][a] * g[i][b] for i in range(m)) for b in range(no)] for a in range(no)]
    return dict(k=k, m=m, no=no, E=E, g=g, Mq=Mq, G=G)


def check_system(d, Q, S):
    """The eleven conjuncts of `QuotientSystem`, with k in place of 14."""
    k, no, m, E, g, Mq, G = (d[x] for x in ("k", "no", "m", "E", "g", "Mq", "G"))
    R = range(no)
    d_ = lambda a, b: 1 if a == b else 0
    errs = []
    if not all(0 <= Q[a][b] <= 2 for a in R for b in R): errs.append("Q range")
    if not all(Q[a][a] == 0 for a in R): errs.append("Q diag")
    if not all(Q[a][b] == Q[b][a] for a in R for b in R): errs.append("Q symm")
    if not all(sum(Q[a]) == k - 2 for a in R): errs.append("Q row")
    if not all(sum(Q[a][w] * Q[w][b] for w in R) + Q[a][b] + Mq[a][b] == (k - 2) * d_(a, b) + 4
               for a in R for b in R): errs.append("U")
    if not all(sum(E[v][w] * Q[a][w] for w in R) + 2 * E[v][a] == 4
               for a in R for v in range(m)): errs.append("Ue")
    if not all(S[a][b] in (-1, 0, 1) for a in R for b in R): errs.append("S range")
    if not all(S[a][b] == S[b][a] for a in R for b in R): errs.append("S symm")
    if not all(sum(S[a][w] * S[w][b] for w in R) + S[a][b] == (k - 2) * d_(a, b) - G[a][b]
               for a in R for b in R): errs.append("S")
    if not all(sum(g[i][w] * S[a][w] for w in R) == 0 for a in R for i in range(m)):
        errs.append("So")
    if not all((Q[a][b] == 1) == (S[a][b] != 0) for a in R for b in R): errs.append("Q1 iff S")
    return errs


class Enc:
    def __init__(self):
        self.n = 0
        self.cl = []
        self.defs = []  # (lit, fn) to evaluate aux variables from a base assignment

    def new(self):
        self.n += 1
        return self.n

    def add(self, c):
        self.cl.append(list(c))

    def exactly_one(self, lits):
        self.add(lits)
        for a, b in itertools.combinations(lits, 2):
            self.add([-a, -b])

    def and_(self, lits):
        x = self.new()
        for l in lits:
            self.add([-x, l])
        self.add([x] + [-l for l in lits])
        return x

    def counter(self, lits, cap):
        """Totalizer: returns u[1..cap] with u[j] <-> (sum >= j), u[cap] meaning >= cap."""
        def build(ls):
            if len(ls) == 1:
                return [ls[0]]
            h = len(ls) // 2
            a, b = build(ls[:h]), build(ls[h:])
            size = min(cap, len(ls))
            r = [self.new() for _ in range(size)]
            A, B_ = len(a), len(b)
            for i in range(A + 1):
                for j in range(B_ + 1):
                    if i + j >= 1:  # a_i & b_j -> r_{min(i+j, size)}
                        c = [r[min(i + j, size) - 1]]
                        if i: c.append(-a[i - 1])
                        if j: c.append(-b[j - 1])
                        self.add(c)
                    if i + j + 1 <= size:  # ~a_{i+1} & ~b_{j+1} -> ~r_{i+j+1}
                        c = [-r[i + j]]
                        if i < A: c.append(a[i])
                        if j < B_: c.append(b[j])
                        self.add(c)
            return r
        if not lits:
            return []
        return build(list(lits))

    def equals(self, u, nmax, guards, t):
        """guards (list of literals that must all hold) -> count == t.
        u: counter outputs, nmax: number of counted literals."""
        neg = [-x for x in guards]
        if t < 0 or t > nmax:
            self.add(neg)
            return
        if t >= 1:
            self.add(neg + [u[t - 1]])
        if t + 1 <= len(u):
            self.add(neg + [-u[t]])


def encode(d):
    k, no, m, E, g, Mq, G = (d[x] for x in ("k", "no", "m", "E", "g", "Mq", "G"))
    e = Enc()
    R = range(no)
    P, B, s = {}, {}, {}
    for a, b in itertools.combinations(R, 2):
        P[a, b] = P[b, a] = e.new()
        B[a, b] = B[b, a] = e.new()
        s[a, b] = s[b, a] = e.new()
    base = e.n
    for a, b in itertools.combinations(R, 2):
        e.add([-P[a, b], -B[a, b]])
    nB = k - 4
    for a in R:
        others = [w for w in R if w != a]
        e.exactly_one([P[a, w] for w in others])
        u = e.counter([B[a, w] for w in others], nB + 1)
        e.equals(u, len(others), [], nB)
    # (Ue) and (So)
    for a in R:
        for v in range(m):
            W = [w for w in R if w != a and E[v][w]]
            pi = e.new()  # partner of a lies over edge v
            e.add([-pi] + [P[a, w] for w in W])
            for w in W:
                e.add([pi, -P[a, w]])
            u = e.counter([B[a, w] for w in W], 5)
            plus = []
            for w in W:
                # g_v(w) S(a, w) = +1  <->  B(a, w) and (s(a, w) <-> g_v(w) = +1)
                sl = s[a, w] if g[v][w] == 1 else -s[a, w]
                plus.append(e.and_([B[a, w], sl]))
            up = e.counter(plus, 3)
            for piv in (0, 1):
                gd = [pi] if piv else [-pi]
                tB = 4 - 2 * E[v][a] - 2 * piv
                e.equals(u, len(W), gd, tB)
                if tB % 2 or tB < 0:
                    e.add([-x for x in gd])
                else:
                    e.equals(up, len(plus), gd, tB // 2)
    # (U) and (S), off-diagonal
    for a, b in itertools.combinations(R, 2):
        W = [w for w in R if w not in (a, b)]
        cw = [e.and_([B[a, w], B[w, b]]) for w in W]
        nw = []
        for w, c_ in zip(W, cw):
            x = e.new()  # c_ and s(a, w) != s(w, b)
            s1, s2 = s[a, w], s[w, b]
            e.add([-x, c_]); e.add([-x, s1, s2]); e.add([-x, -s1, -s2])
            e.add([x, -c_, -s1, s2]); e.add([x, -c_, s1, -s2])
            nw.append(x)
        uc = e.counter(cw, 5)
        un = e.counter(nw, 5)
        x1, x2 = e.new(), e.new()  # x1 = B(b, p(a)), x2 = B(a, p(b))
        for w in W:
            e.add([-P[a, w], -x1, B[w, b]]); e.add([-P[a, w], x1, -B[w, b]])
            e.add([-P[b, w], -x2, B[a, w]]); e.add([-P[b, w], x2, -B[a, w]])
        e.add([-P[a, b], -x1]); e.add([-P[a, b], -x2])
        for pv, bv, sv, v1, v2 in itertools.product((0, 1), repeat=5):
            if pv and bv:
                continue
            if sv and not bv:
                continue  # s is free when B = 0; enumerate it only under B
            gd = [P[a, b] if pv else -P[a, b], B[a, b] if bv else -B[a, b],
                  x1 if v1 else -x1, x2 if v2 else -x2]
            if bv:
                gd.append(s[a, b] if sv else -s[a, b])
            q = 2 * pv + bv
            tc = 4 - Mq[a][b] - q - 2 * v1 - 2 * v2
            e.equals(uc, len(cw), gd, tc)
            if not 0 <= tc <= len(cw):
                continue
            S_ab = (2 * sv - 1) if bv else 0
            twon = tc + S_ab + G[a][b]
            if twon % 2:
                e.add([-x for x in gd])
            else:
                e.equals(un, len(nw), gd, twon // 2)
    return e, dict(P={f"{a},{b}": P[a, b] for a, b in itertools.combinations(R, 2)},
                   B={f"{a},{b}": B[a, b] for a, b in itertools.combinations(R, 2)},
                   s={f"{a},{b}": s[a, b] for a, b in itertools.combinations(R, 2)},
                   base=base)


def base_assignment(vm, Q, S):
    val = {}
    for key in vm["P"]:
        a, b = map(int, key.split(","))
        val[vm["P"][key]] = Q[a][b] == 2
        val[vm["B"][key]] = Q[a][b] == 1
        val[vm["s"][key]] = S[a][b] == 1
    return val


def extends(e, val):
    """Is the base assignment `val` extendable to a model of e.cl?  Unit propagation over the
    auxiliary variables only (they are all functionally defined), then a clause check."""
    val = dict(val)
    changed = True
    while changed:
        changed = False
        for c in e.cl:
            unk = [l for l in c if abs(l) not in val]
            if any(val.get(abs(l)) == (l > 0) for l in c if abs(l) in val):
                continue
            if not unk:
                return False, c
            if len(unk) == 1:
                l = unk[0]
                val[abs(l)] = l > 0
                changed = True
    for c in e.cl:
        if not any(val.get(abs(l)) == (l > 0) for l in c):
            return False, c
    if len(val) != e.n:
        return False, "undetermined aux variables: %d" % (e.n - len(val))
    return True, val


def control_data(name):
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import numpy as np
    import z2_bvls_positive_control as ctl
    A, t = ctl.paley9() if name == "paley9" else ctl.bvls()
    n = len(A)
    k = int(A[0].sum())
    m = k // 2
    r = [i for i in range(n) if t[i] == i][0]
    N = [v for v in range(n) if A[r, v]]
    Dl = [v for v in range(n) if v != r and not A[r, v]]
    edge, Ed = {}, []
    for x in N:
        if x not in edge:
            edge[x] = edge[t[x]] = len(Ed)
            Ed.append((x, t[x]))
    pts = {y: tuple(sorted(p for p in N if A[y, p])) for y in Dl}
    orb, O = {}, []
    for y in Dl:
        if y not in orb:
            orb[y] = orb[t[y]] = len(O)
            O.append((y, t[y]))
    no = len(O)
    E = [[int(any(edge[p] == v for p in pts[O[o][0]])) for o in range(no)] for v in range(m)]
    g = [[sum((1 if p == Ed[i][0] else -1) for p in pts[O[o][0]] if edge[p] == i)
          for o in range(no)] for i in range(m)]
    Q = [[0] * no for _ in range(no)]
    S = [[0] * no for _ in range(no)]
    for o, (y, _) in enumerate(O):
        for o2, (z, tz) in enumerate(O):
            Q[o][o2] = int(A[y, z] + A[y, tz])
            S[o][o2] = int(A[y, z]) - int(A[y, tz])
    return finish(k, m, no, E, g), Q, S


# ---------------------------------------------------------------------------------------
# Symmetry split.  A relabelling of N(a) that preserves the matching is a pair (perm of the
# 7 edges, twin swap per edge).  It permutes the 42 orbits (sigma) and maps rep o to rep(sigma o)
# or to its flip (sign eps_o).  If E, Mq, G, g transform as checked in `group_check`, then
# (Q, S) is a quotient system iff Q'(sigma o, sigma o') = Q(o, o'),
# S'(sigma o, sigma o') = eps_o eps_o' S(o, o') is one.  So the partner of orbit 0 may be
# assumed to be a representative of its orbit under the stabilizer of orbit 0.

def point_map(perm, flips):
    return [2 * perm[p // 2] + ((p % 2) ^ flips[p // 2]) for p in range(14)]


def orbit_action(pm):
    reps = [NE_PAIRS[r] for r in REP_TAB]
    idx = {}
    for o, (p, q) in enumerate(reps):
        idx[(p, q)] = (o, 1)
        idx[tuple(sorted((p ^ 1, q ^ 1)))] = (o, -1)
    sig, eps = [], []
    for (p, q) in reps:
        o2, e2 = idx[tuple(sorted((pm[p], pm[q])))]
        sig.append(o2)
        eps.append(e2)
    return sig, eps


def group_check(d):
    """Check invariance of the constants for generators of the group of order 2^7 7!."""
    gens = [(list(range(7)), [1] + [0] * 6)]
    for i in range(6):
        pr = list(range(7)); pr[i], pr[i + 1] = pr[i + 1], pr[i]
        gens.append((pr, [0] * 7))
    for perm, flips in gens:
        sig, eps = orbit_action(point_map(perm, flips))
        assert sorted(sig) == list(range(42))
        R = range(42)
        assert all(d["Mq"][sig[a]][sig[b]] == d["Mq"][a][b] for a in R for b in R)
        assert all(d["E"][perm[v]][sig[a]] == d["E"][v][a] for v in range(7) for a in R)
        assert all(d["G"][sig[a]][sig[b]] == eps[a] * eps[b] * d["G"][a][b] for a in R for b in R)
        for i in range(7):
            ratios = {d["g"][perm[i]][sig[w]] * eps[w] * d["g"][i][w] for w in R if d["g"][i][w]}
            assert len(ratios) == 1, ratios  # g_{perm i}(sigma w) = eta_i eps_w g_i(w)
    return len(gens)


def stabilizer_classes():
    seen = set()
    sigs = []
    for perm in itertools.permutations(range(7)):
        for fl in itertools.product((0, 1), repeat=7):
            sig, _ = orbit_action(point_map(perm, fl))
            t = tuple(sig)
            if t not in seen:
                seen.add(t)
                sigs.append(t)
    stab = [t for t in sigs if t[0] == 0]
    cls, done = [], set()
    for w in range(1, 42):
        if w in done:
            continue
        orbit = sorted({t[w] for t in stab})
        done |= set(orbit)
        cls.append(orbit)
    return len(sigs), len(stab), cls


def write_dimacs(e, path):
    with open(path, "w") as f:
        f.write(f"p cnf {e.n} {len(e.cl)}\n")
        for c in e.cl:
            f.write(" ".join(map(str, c)) + " 0\n")


def read_model(path):
    val = {}
    for line in open(path):
        if line.startswith("v "):
            for x in line.split()[1:]:
                x = int(x)
                if x:
                    val[abs(x)] = x > 0
    return val


def selftest():
    # Totalizer: exhaustive check of the defining equivalence on small sizes.
    for n_, cap in ((1, 2), (3, 2), (4, 5), (5, 3), (6, 4)):
        e = Enc()
        xs = [e.new() for _ in range(n_)]
        u = e.counter(xs, cap)
        for bits in itertools.product((0, 1), repeat=n_):
            val = {x: bool(b) for x, b in zip(xs, bits)}
            ok, full = extends(e, val)
            assert ok, (n_, cap, bits, full)
            got = [full[x] for x in u]
            want = [sum(bits) >= j for j in range(1, len(u) + 1)]
            assert got == want, (n_, cap, bits, got, want)
        print(f"totalizer n={n_} cap={cap}: outputs forced to the intended counts")
    for name in ("paley9", "bvls"):
        d, Q, S = control_data(name)
        errs = check_system(d, Q, S)
        print(f"{name}: k={d['k']} orbits={d['no']} check_system errors: {errs or 'none'}")
        assert not errs
        e, vm = encode(d)
        ok, bad = extends(e, base_assignment(vm, Q, S))
        print(f"{name}: vars={e.n} clauses={len(e.cl)} actual quotient satisfies CNF: {ok}"
              + ("" if ok else f" (violated {bad})"))
        # every variable is determined by the base assignment through propagation, so the
        # aux variables are definitions, not free choices
        assert ok
        # mutation: break one symmetric pair of S and expect a violated clause
        if d["no"] > 2:
            a, b = next((a, b) for a in range(d["no"]) for b in range(d["no"])
                        if a < b and S[a][b] != 0)
            S2 = [row[:] for row in S]
            S2[a][b] = S2[b][a] = -S[a][b]
            ok2, _ = extends(e, base_assignment(vm, Q, S2))
            print(f"{name}: one sign flipped -> CNF rejects: {not ok2}")
            assert not ok2
    d = conway_data()
    print("conway: k=14 orbits=42, G diag:", {d["G"][o][o] for o in range(42)},
          "Mq diag:", {d["Mq"][o][o] for o in range(42)})


def main():
    cmd = sys.argv[1]
    if cmd == "selftest":
        selftest()
    elif cmd == "encode":
        d = conway_data()
        e, vm = encode(d)
        write_dimacs(e, sys.argv[2])
        with open(sys.argv[2] + ".map.json", "w") as f:
            json.dump(vm, f)
        print(f"wrote {sys.argv[2]}: vars={e.n} clauses={len(e.cl)}")
    elif cmd == "split":
        d = conway_data()
        print("generators checked:", group_check(d))
        ng, ns, cls = stabilizer_classes()
        reps = [NE_PAIRS[r] for r in REP_TAB]
        print(f"group acts on orbits as {ng} permutations, stabilizer of orbit 0: {ns}")
        e, vm = encode(d)
        base_cl = len(e.cl)
        out = sys.argv[2]
        for c in cls:
            w = c[0]
            kind = d["Mq"][0][w]
            name = f"{out}/z2_quotient_p0_{w:02d}.cnf"
            e.cl.append([vm["P"][f"0,{w}"]])
            write_dimacs(e, name)
            e.cl.pop()
            print(f"case partner(0) = {w} {reps[w]} |e(0)&e(w)|={kind} class size {len(c)} -> {name}")
        assert len(e.cl) == base_cl and sum(len(c) for c in cls) == 41
        with open(f"{out}/z2_quotient.cnf.map.json", "w") as f:
            json.dump(vm, f)
    elif cmd == "split2":
        # Second level: in case P(0, w), fix the partner of a second orbit o1 up to the
        # pointwise stabilizer of 0, w and o1.  o1 is chosen to give the most classes.
        d = conway_data()
        group_check(d)
        sigs = set()
        for perm in itertools.permutations(range(7)):
            for fl in itertools.product((0, 1), repeat=7):
                sigs.add(tuple(orbit_action(point_map(perm, fl))[0]))
        reps = [NE_PAIRS[r] for r in REP_TAB]
        e, vm = encode(d)
        base_cl = len(e.cl)
        out = sys.argv[2]
        total = 0
        for w in (1, 2, 22):
            st = [t for t in sigs if t[0] == 0 and t[w] == w]
            best = None
            for o1 in range(1, 42):
                if o1 == w:
                    continue
                st1 = [t for t in st if t[o1] == o1]
                cls, done = [], set()
                for x in range(42):
                    if x in (0, w, o1) or x in done:
                        continue
                    orb = {t[x] for t in st1}
                    done |= orb
                    cls.append(sorted(orb))
                if best is None or len(cls) > len(best[1]):
                    best = (o1, cls)
            o1, cls = best
            assert sum(len(c) for c in cls) == 39
            for c in cls:
                x = c[0]
                name = f"{out}/z2_q2_p0_{w:02d}_o{o1:02d}_{x:02d}.cnf"
                e.cl.append([vm["P"][f"0,{w}"]])
                e.cl.append([vm["P"][f"{min(o1, x)},{max(o1, x)}"]])
                write_dimacs(e, name)
                e.cl.pop(); e.cl.pop()
                total += 1
                print(f"case P(0,{w}) {reps[w]}, partner({o1}) {reps[o1]} = {x} {reps[x]}"
                      f" class size {len(c)} -> {name}")
        assert len(e.cl) == base_cl
        print("subcases:", total)
    elif cmd == "check":
        vm = json.load(open(sys.argv[2] + ".map.json"))
        val = read_model(sys.argv[3])
        d = conway_data()
        Q = [[0] * 42 for _ in range(42)]
        S = [[0] * 42 for _ in range(42)]
        for key in vm["P"]:
            a, b = map(int, key.split(","))
            q = 2 * val[vm["P"][key]] + val[vm["B"][key]]
            sg = (1 if val[vm["s"][key]] else -1) if q == 1 else 0
            Q[a][b] = Q[b][a] = q
            S[a][b] = S[b][a] = sg
        errs = check_system(d, Q, S)
        print("QuotientSystem check:", errs or "all eleven conjuncts hold")
        json.dump(dict(Q=Q, S=S), open(sys.argv[3] + ".QS.json", "w"))


if __name__ == "__main__":
    main()
