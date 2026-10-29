#!/usr/bin/env python3
"""K-stabilizer normal form for the sparse K-types r01-r07 (prompt 29, Step 1).

Data only (EXPLORED).  Standard library only; imports nothing from the repository.
Every table is recomputed from the Lean definitions:

  twin14 a        = 2 * (a // 2) + (1 - a % 2)                 (Conway/Z84Relabel.lean)
  nePairs         lexicographic (a, b), a < b, a // 2 != b // 2 (Conway/Z84Subconstituent.lean)
  flip84 y        = pidx (sort (twin14 p, twin14 q))            (Conway/Z2Block.lean)
  rep / orb       orbit representatives: p even, nePairs order  (Conway/Z2Quotient.lean)
  lo c = 2c, hi c = 2c + 1, bs o = o // 2, mt o                 (Conway/Z2NoTwin.lean)
  e1t / e2t       edge-pair c = {e1t[c], e2t[c]}                (Conway/Z2NoTwin.lean)
  rhoP pi y       = pidx (sort (pi p, pi q))                    (Conway/Z2Cases.lean)
  repTab          the 29 K-types as 21-bit vectors              (Conway/Z2KTypeDefs.lean)

Group: G_r = { pi in Z2 wr S7 on the 14 neighbours : fixG pi g_r }, with
  fixG pi g = all c : nth g c == nth g (bs (orb (rhoP pi (rep (lo c)))))
(the Boolean check used in Conway/Z2KTypeNF.lean).

Partner candidates of a far-vertex orbit y (given the known pairs: the K pairs lo c - hi c for c
in K, and the fixed pairs of earlier levels): every orbit z with
  z != y;
  not (z = mt y and bs y not in K)        (K2 X (bs y) would follow, `K2_of_mate`);
  not (z lies in a known pair {u, v} and y is not the other end)  (`pairAt_unique`).

Usage:
  python3 -I scripts/z2_ktype_nf_plan.py table            # Checkpoint 1 table
  python3 -I scripts/z2_ktype_nf_plan.py evalcheck FILE   # compare with Lean #eval output
  python3 -I scripts/z2_ktype_nf_plan.py json FILE        # plan (y1, reps, tables) as JSON
  python3 -I scripts/z2_ktype_nf_plan.py lean FILE        # Lean data module
"""
import itertools
import json
import sys

# ---------------------------------------------------------------- Lean definitions

def twin14(a):
    return 2 * (a // 2) + (1 - a % 2)


NE_PAIRS = [(a, b) for a in range(14) for b in range(14) if a < b and a // 2 != b // 2]
assert len(NE_PAIRS) == 84
PIDX = {p: i for i, p in enumerate(NE_PAIRS)}


def sortp(u, v):
    return (u, v) if u < v else (v, u)


def flip84(y):
    p, q = NE_PAIRS[y]
    return PIDX[sortp(twin14(p), twin14(q))]


REP = [y for y in range(84) if NE_PAIRS[y][0] % 2 == 0]
assert len(REP) == 42
ORB = [0] * 84
for o, y in enumerate(REP):
    ORB[y] = o
    ORB[flip84(y)] = o

E1T = [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 5]
E2T = [1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 3, 4, 5, 6, 4, 5, 6, 5, 6, 6]
CIDX = {(E1T[c], E2T[c]): c for c in range(21)}


def lo(c):
    return 2 * c


def hi(c):
    return 2 * c + 1


def bs(o):
    return o // 2


def mt(o):
    return o + 1 if o % 2 == 0 else o - 1


# Sanity: bs of an orbit is the edge-pair of its points; lo and hi are mates.
for o in range(42):
    p, q = NE_PAIRS[REP[o]]
    assert CIDX[sortp(p // 2, q // 2)] == bs(o), o


def rhoP(pi, y):
    p, q = NE_PAIRS[y]
    return PIDX[sortp(pi[p], pi[q])]


def orb_act(pi):
    """Action of pi on the 42 orbits."""
    return tuple(ORB[rhoP(pi, REP[o])] for o in range(42))


# The 29 K-types, as edge lists of the bits set (Conway/Z2KTypeDefs.lean `repTab`).
REP_TAB_BITS = [
    [], [0], [0, 6], [0, 11], [0, 1, 6], [0, 6, 11], [0, 6, 15], [0, 11, 18],
    [0, 1, 6, 15], [0, 2, 6, 11], [0, 6, 11, 15], [0, 6, 11, 18], [0, 6, 15, 18],
    [0, 6, 15, 20], [0, 1, 6, 15, 18], [0, 1, 6, 15, 20], [0, 2, 6, 11, 18],
    [0, 3, 6, 11, 15], [0, 6, 11, 15, 18], [0, 6, 11, 15, 20], [0, 6, 11, 18, 20],
    [0, 1, 6, 15, 16, 18], [0, 1, 6, 15, 18, 20], [0, 2, 6, 11, 18, 20],
    [0, 3, 6, 11, 15, 20], [0, 4, 6, 11, 15, 18], [0, 6, 11, 15, 18, 20],
    [0, 2, 6, 11, 18, 19, 20], [0, 5, 6, 11, 15, 18, 20]]
NAMES = {1: "P2", 2: "P3", 3: "2P2", 4: "C3", 5: "P4", 6: "P3+P2", 7: "3P2"}


def gvec(r):
    return [c in REP_TAB_BITS[r] for c in range(21)]


def perm_of(sigma, swaps):
    """pi (2v + i) = 2 sigma(v) + (i xor s_v)."""
    return tuple(2 * sigma[a // 2] + ((a % 2) ^ swaps[a // 2]) for a in range(14))


def perm_ok(pi):
    if sorted(pi) != list(range(14)):
        return False
    return all(pi[twin14(a)] == twin14(pi[a]) for a in range(14))


def fixG(pi, g):
    return all(g[c] == g[bs(ORB[rhoP(pi, REP[lo(c)])])] for c in range(21))


def check_group_def():
    """fixG ignores the within-edge swaps, and on S7 it is exactly the edge-set stabilizer."""
    ident = tuple(range(7))
    for sw in itertools.product((0, 1), repeat=7):
        pi = perm_of(ident, sw)
        assert perm_ok(pi)
        for r in range(29):
            assert fixG(pi, gvec(r)), (sw, r)
    for r in range(1, 8):
        g = gvec(r)
        edges = {(E1T[c], E2T[c]) for c in range(21) if g[c]}
        for sigma in itertools.permutations(range(7)):
            pi = perm_of(sigma, (0,) * 7)
            same = {sortp(sigma[a], sigma[b]) for a, b in edges} == edges
            assert fixG(pi, g) == same, (r, sigma)


def group(r):
    """G_r as (pi, orbit action) pairs."""
    g = gvec(r)
    edges = {(E1T[c], E2T[c]) for c in range(21) if g[c]}
    out = []
    for sigma in itertools.permutations(range(7)):
        if {sortp(sigma[a], sigma[b]) for a, b in edges} != edges:
            continue
        for sw in itertools.product((0, 1), repeat=7):
            pi = perm_of(sigma, sw)
            out.append((pi, orb_act(pi)))
    # Every element must pass the Lean check; no element outside may pass it.
    for pi, _ in out[:: max(1, len(out) // 200)]:
        assert perm_ok(pi) and fixG(pi, g)
    return out


# ---------------------------------------------------------------- candidates and classes

def known_k(g):
    return [(lo(c), hi(c)) for c in range(21) if g[c]]


def candidates(y, g, known):
    """Orbits that the partner of orbit y can be, given the known pairs."""
    out = []
    for z in range(42):
        if z == y:
            continue
        if z == mt(y) and not g[bs(y)]:
            continue
        bad = False
        for u, v in known:
            if (z == u and y != v) or (z == v and y != u):
                bad = True
                break
        if bad:
            continue
        out.append(z)
    return out


def stab_pairs(G, known_fixed):
    """Elements of G that keep each fixed pair {u, v} as a set."""
    out = []
    for pi, act in G:
        if all({act[u], act[v]} == {u, v} for u, v in known_fixed):
            out.append((pi, act))
    return out


def classes(H, y, cands):
    """Orbits of Stab_H(y) on cands; returns (reps, witness per candidate)."""
    Hy = [(pi, act) for pi, act in H if act[y] == y]
    cs = set(cands)
    seen = {}
    reps = []
    for z in cands:
        if z in seen:
            continue
        reps.append(z)
        for pi, act in Hy:
            w = act[z]
            assert w in cs
            if w not in seen:
                seen[w] = (z, pi)  # pi sends rep z to w
    return reps, seen, len(Hy)


def best_y(H, g, known, exclude):
    """All y minimizing the class count, with the count."""
    res = []
    for y in range(42):
        if g[bs(y)] or y in exclude:
            continue
        cands = candidates(y, g, known)
        reps, _, _ = classes(H, y, cands)
        res.append((len(reps), y))
    m = min(n for n, _ in res)
    return m, [y for n, y in res if n == m]


def plan(r):
    g = gvec(r)
    G = group(r)
    kk = known_k(g)
    n1, ys1 = best_y(G, g, kk, set())
    y1 = ys1[0]
    reps1, wit1, hy1 = classes(G, y1, candidates(y1, g, kk))
    level2 = []
    for s1 in reps1:
        H = stab_pairs(G, [(y1, s1)])
        known = kk + [(y1, s1)]
        n2, ys2 = best_y(H, g, known, {y1, s1})
        y2 = ys2[0]
        reps2, wit2, hy2 = classes(H, y2, candidates(y2, g, known))
        level2.append(dict(s1=s1, y2=y2, ties=ys2, reps=reps2, wit=wit2, stab=hy2,
                           cands=len(candidates(y2, g, known))))
    return dict(r=r, g=g, G=len(G), y1=y1, ties1=ys1, reps1=reps1, wit1=wit1, stab1=hy1,
                cands1=len(candidates(y1, g, kk)), level2=level2)


def orbit_str(o):
    p, q = NE_PAIRS[REP[o]]
    return f"o{o}(y{REP[o]}={{{p},{q}}})"


def table():
    print("plain cubes (Conway/Z2KTypeCubes.lean): ktTree1 42 cubes, ktTree2 1602 cubes")
    print("r  type   |G_r|   y1 (ties)                      cand1 cls1 | lvl-2 total  "
          "per level-1 case (y2: cands -> classes)")
    for r in range(1, 8):
        P = plan(r)
        tot2 = sum(len(c["reps"]) for c in P["level2"])
        per = " ".join(f"{len(c['reps'])}" for c in P["level2"])
        ties = ",".join(str(y) for y in P["ties1"])
        print(f"{r:<2} {NAMES[r]:<6} {P['G']:>6}  y1={orbit_str(P['y1'])} ties[{ties}]"
              f"  {P['cands1']:>3} {len(P['reps1']):>4} | {tot2:>5}  [{per}]")
        for c in P["level2"]:
            t2 = ",".join(str(y) for y in c["ties"])
            print(f"     s1={orbit_str(c['s1'])}  y2={orbit_str(c['y2'])} ties[{t2}]  "
                  f"|stab|={c['stab']} cands={c['cands']} classes={len(c['reps'])}")


# ---------------------------------------------------------------- Lean #eval cross-check

def evalcheck(path):
    """Compare the Lean #eval output (lines `key value`) with the Python tables."""
    want = {}
    want["flip84"] = [flip84(y) for y in range(84)]
    want["orb"] = [ORB[y] for y in range(84)]
    want["rep"] = REP
    want["e1e2"] = [[E1T[c], E2T[c]] for c in range(21)]
    want["bsorb"] = [bs(ORB[y]) for y in range(84)]
    pi = perm_of((3, 0, 6, 1, 5, 2, 4), (1, 0, 0, 1, 1, 0, 1))
    want["rhoP"] = [rhoP(pi, y) for y in range(84)]
    want["fixG"] = [int(fixG(pi, gvec(r))) for r in range(29)]
    want["repbits"] = REP_TAB_BITS
    got = {}
    with open(path) as f:
        for line in f:
            line = line.strip().strip('"')
            if not line or " " not in line:
                continue
            k, v = line.split(" ", 1)
            got[k] = json.loads(v)
    ok = True
    for k in ["flip84", "orb", "rep", "e1e2", "bsorb", "rhoP", "fixG", "repbits"]:
        same = got.get(k) == want[k]
        ok &= same
        print(f"{k:8} {'MATCH' if same else 'DIFFER'}")
    print("all match" if ok else "MISMATCH")
    return ok


# ---------------------------------------------------------------- output

def plan_json(path):
    out = []
    for r in range(1, 8):
        P = plan(r)
        lv2 = []
        for c in P["level2"]:
            lv2.append(dict(s1=c["s1"], y2=c["y2"], reps=c["reps"],
                            tab={str(z): list(pi) for z, (_, pi) in c["wit"].items()}))
        out.append(dict(r=r, G=P["G"], y1=P["y1"], reps1=P["reps1"],
                        tab1={str(z): list(pi) for z, (_, pi) in P["wit1"].items()},
                        level2=lv2))
    with open(path, "w") as f:
        json.dump(out, f)


# ---------------------------------------------------------------- Lean replica of lkCheck

def in_orb(w, z):
    return w == z or w == flip84(z)


def lk_check(g, kn, y, reps, tab, z):
    """`KTypeNF.lkCheck` on far vertices (kn, reps, y, z far vertices; tab 84 rows)."""
    if in_orb(z, y):
        return True
    if ORB[z] == mt(ORB[y]) and not g[bs(ORB[y])]:
        return True
    kp = [(REP[lo(c)], REP[hi(c)]) for c in range(21) if g[c]] + list(kn)
    if any((in_orb(z, u) and not in_orb(y, v)) or (in_orb(z, v) and not in_orb(y, u))
           for u, v in kp):
        return True
    pi = tuple(tab[z][a] % 14 for a in range(14))
    if not (perm_ok(pi) and fixG(pi, g)):
        return False
    for u, v in kn:
        a, b = rhoP(pi, u), rhoP(pi, v)
        if not ((in_orb(a, u) and in_orb(b, v)) or (in_orb(a, v) and in_orb(b, u))):
            return False
    return in_orb(rhoP(pi, y), y) and any(in_orb(rhoP(pi, s), z) for s in reps)


IDROW = list(range(14))


def far_table(wit):
    """84 rows: the witness of the orbit of z, identity where z needs none."""
    return [list(wit[ORB[z]][1]) if ORB[z] in wit else IDROW for z in range(84)]


def lean_data(r):
    """Far-vertex data of type r: y1, reps1, tab1, and per case (s1, y2, reps2, tab2)."""
    P = plan(r)
    g = P["g"]
    y1 = REP[P["y1"]]
    tab1 = far_table(P["wit1"])
    cases = []
    for c in P["level2"]:
        cases.append((REP[c["s1"]], REP[c["y2"]], [REP[o] for o in c["reps"]],
                      far_table(c["wit"])))
    reps1 = [c[0] for c in cases]
    assert all(lk_check(g, [], y1, reps1, tab1, z) for z in range(84)), r
    for s1, y2, reps2, tab2 in cases:
        assert all(lk_check(g, [(y1, s1)], y2, reps2, tab2, z) for z in range(84)), (r, s1)
    return P, y1, tab1, cases


def fin(v):
    return f"⟨{v}, by decide⟩"


def lean_tab(tab):
    return "[" + ",\n    ".join("[" + ", ".join(map(str, row)) + "]" for row in tab) + "]"


def lean_module(r):
    P, y1, tab1, cases = lean_data(r)
    nm = f"R{r}"
    out = []
    w = out.append
    w("/-")
    w(f"  Conway/Z2KTypeNF{nm}.lean")
    w("")
    w(f"  Normal-form data of K-type r = {r} ({NAMES[r]}), generated by")
    w("  `python3 -I scripts/z2_ktype_nf_plan.py lean DIR` (docs/hz2_paths/35_ktype_normal_form.md).")
    w(f"  |G_r| = {P['G']}.  Level 1: partner of y1 = {y1} = {{{NE_PAIRS[y1][0]}, "
      f"{NE_PAIRS[y1][1]}}}, {len(cases)} cases.  Level 2: "
      f"{sum(len(c[2]) for c in cases)} cases.")
    w("  The tables are data; `check1_ok` and `check2_i` verify them with `decide +kernel`.")
    w("")
    w("  Status: PROVED (choice-free) where the `#print axioms` line at the end is a subset of")
    w("  [propext, Quot.sound].  No CNF is refuted here.")
    w("-/")
    w("import Conway.Z2KTypeNF")
    w("")
    w("namespace Matrix99")
    w("namespace Z2Block")
    w("namespace KTypeNF")
    w(f"namespace {nm}")
    w("")
    w(f"def tab1 : List (List Nat) :=\n  {lean_tab(tab1)}")
    w("")
    for i, (s1, y2, reps2, tab2) in enumerate(cases):
        w(f"/-- Level-1 case {i}: partner of y1 in the orbit of {s1} = "
          f"{{{NE_PAIRS[s1][0]}, {NE_PAIRS[s1][1]}}}; split on y2 = {y2}, "
          f"{len(reps2)} children. -/")
        w(f"def c{i} : Case1 where")
        w(f"  s1 := {fin(s1)}")
        w(f"  y2 := {fin(y2)}")
        w(f"  reps2 := [{', '.join(fin(s) for s in reps2)}]")
        w(f"  tab2 :=\n    {lean_tab(tab2)}")
        w("")
    w(f"def cases : List Case1 := [{', '.join(f'c{i}' for i in range(len(cases)))}]")
    w("")
    w(f"def nf : TypeNF := ⟨{fin(y1)}, tab1, cases⟩")
    w("")
    w("/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/")
    w(f"theorem check1_ok : check1 {r} nf = true := by decide +kernel")
    w("")
    for i in range(len(cases)):
        w("/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/")
        w(f"theorem check2_{i} : check2 {r} nf.y1 c{i} = true := by decide +kernel")
        w("")
    w("/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/")
    w(f"theorem check2_ok : nf.cases.all (check2 {r} nf.y1) = true := by")
    w(f"  show cases.all (check2 {r} nf.y1) = true")
    w("  unfold cases")
    w("  rw [" + ", ".join(["List.all_cons"] * len(cases) + ["List.all_nil"]) + "]")
    w("  rw [" + ", ".join(f"check2_{i}" for i in range(len(cases))) + "]")
    w("  rfl")
    w("")
    w(f"end {nm}")
    w("end KTypeNF")
    w("end Z2Block")
    w("end Matrix99")
    w("")
    pre = f"Matrix99.Z2Block.KTypeNF.{nm}"
    w(f"#print axioms {pre}.check1_ok")
    for i in range(len(cases)):
        w(f"#print axioms {pre}.check2_{i}")
    w(f"#print axioms {pre}.check2_ok")
    return "\n".join(out) + "\n"


def write_lean(d):
    for r in range(1, 8):
        with open(f"{d}/Z2KTypeNFR{r}.lean", "w") as f:
            f.write(lean_module(r))


def counts():
    for r in range(1, 8):
        P, y1, tab1, cases = lean_data(r)
        print(f"r{r:02d} {NAMES[r]:6} y1={y1} level1={len(cases)} "
              f"level2={sum(len(c[2]) for c in cases)} "
              f"per-case=[{' '.join(str(len(c[2])) for c in cases)}]")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "table"
    if cmd == "table":
        table()
    elif cmd == "evalcheck":
        sys.exit(0 if evalcheck(sys.argv[2]) else 1)
    elif cmd == "groupcheck":
        check_group_def()
        print("fixG: every within-edge swap fixes all 29 types; on S7, fixG = edge-set stabilizer"
              " for r = 1..7")
    elif cmd == "lean":
        write_lean(sys.argv[2])
    elif cmd == "counts":
        counts()
    elif cmd == "json":
        plan_json(sys.argv[2])
    else:
        sys.exit(f"unknown command {cmd}")
