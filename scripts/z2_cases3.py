#!/usr/bin/env python3
"""Third-level normal form for the hZ2 subcases Z2_c2_s2, Z2_c2_s6, Z2_c2_s45.

These three second-level subcases (`Conway/Z2Cases2.lean`) hit the 12 h CaDiCaL limit on
omarchy (rc=124, s UNKNOWN, 2026-10-18).  Each one fixes two partner pairs of flip84-orbits:
(y0, cn2) = ({0,2}, {0,3}) and (y1c2, s) = ({4,6}, s).  This script computes, by enumerating
W(B7) = 2^7 x| S7 (645120 matching-preserving permutations of the 14 points), the subgroup G
that maps the set of the two unordered partner pairs onto itself (Lean: `pairOK`; a pair may be
swapped and the two pairs may be exchanged).  It then picks a third far vertex y2 and splits by
the orbit of its partner under H = {g in G : g fixes the orbit of y2}.

Choice of y2 (deterministic): among the far vertices outside the four distinguished orbits,
maximize |H|, then minimize the number of H-classes, then take the smallest index.

For every z in Fin 84 outside the orbit of y2 the table row is a permutation pi in H (as the
list pi(0..13)) and some representative r with rhoP pi r in the orbit of z.  Lean checks every
row in the kernel (`Z2Block.l3Check`); this script also re-checks the rows with the same
predicate before printing.

Status: EXPLORED (finite computation).  The Lean side checks the emitted tables by
`decide +kernel`; the group orders and the choice of y2 are not used by any proof.

Usage:
  python3 -I scripts/z2_cases3.py gen                 # print the Lean data block and a summary
  python3 -I scripts/z2_cases3.py validate DIR PARENT_SHA OUT_DIR
      # check every exported Z2_c2_s{s}_y{y2}_r{r}.cnf in DIR: it must equal the parent
      # cnfZ2b file (sha256 from PARENT_SHA, e.g. proofs/z2_cases/cnf_sha256.txt) with the
      # header count raised by 2 and exactly the two unit clauses x(y2,r), x(y2,flip r)
      # appended; writes OUT_DIR/cnf3_sha256.txt and OUT_DIR/tails.txt
  python3 -I scripts/z2_cases3.py rebuild PARENT.cnf Y2 R OUT.cnf
      # parent cnfZ2b file + the two units x(Y2,R), x(Y2,flip R); compare the sha256 of OUT
      # with proofs/z2_cases3/cnf3_sha256.txt before use
"""
import hashlib
import itertools
import json
import os
import sys

PAIRS = [(a, b) for a in range(14) for b in range(14) if a < b and a // 2 != b // 2]
IDX = {p: i for i, p in enumerate(PAIRS)}


def pidx(a, b):
    return IDX[(min(a, b), max(a, b))]


FLIP = [pidx(a ^ 1, b ^ 1) for a, b in PAIRS]


def xvar(y, z):
    """Lean `Z2Block.Cnf.xvar`."""
    return 1 + min(y, z) * 84 + max(y, z)


def orb(y):
    return frozenset([y, FLIP[y]])


def in_orb(w, z):
    return w == z or w == FLIP[z]


def rho_of(pi):
    return [pidx(pi[a], pi[b]) for a, b in PAIRS]


def group():
    out = []
    for s in itertools.permutations(range(7)):
        for e in itertools.product(range(2), repeat=7):
            pi = [2 * s[i // 2] + ((i % 2) ^ e[i // 2]) for i in range(14)]
            out.append((pi, rho_of(pi)))
    out.sort()
    return out


def pair_ok(rho, L, p):
    """Lean `pairOK (rhoP pi) L p`."""
    return any((in_orb(rho[p[0]], q[0]) and in_orb(rho[p[1]], q[1])) or
               (in_orb(rho[p[0]], q[1]) and in_orb(rho[p[1]], q[0])) for q in L)


def l3_check(L, y2, reps, tab, z):
    """Lean `l3Check L y2 reps tab z` (permOK is automatic for rows taken from W(B7))."""
    if in_orb(z, y2):
        return True
    pi = tab[z]
    assert sorted(pi) == list(range(14)) and all(pi[a ^ 1] == pi[a] ^ 1 for a in range(14))
    rho = rho_of(pi)
    return (all(pair_ok(rho, L, p) for p in L) and in_orb(rho[y2], y2) and
            any(in_orb(rho[r], z) for r in reps))


CY0, CN2, Y1C2 = 0, 1, 44
SUBCASES = [2, 6, 45]


def normal_form(G, s):
    L = [(CY0, CN2), (Y1C2, s)]
    Gs = [(pi, rho) for pi, rho in G if all(pair_ok(rho, L, p) for p in L)]
    dist = {orb(x) for p in L for x in p}
    orbits = sorted({orb(y) for y in range(84)}, key=min)
    best = None
    for o in orbits:
        if o in dist:
            continue
        y2 = min(o)
        H = [(pi, rho) for pi, rho in Gs if orb(rho[y2]) == o]
        classes, seen = [], set()
        for c in orbits:
            if c == o or c in seen:
                continue
            cl = {orb(rho[min(c)]) for _, rho in H}
            seen |= cl
            classes.append(cl)
        key = (-len(H), len(classes), y2)
        if best is None or key < best[0]:
            best = (key, y2, H, classes)
    _, y2, H, classes = best
    reps = sorted(min(min(c) for c in cl) for cl in classes)
    ident = list(range(14))
    tab = []
    for z in range(84):
        if in_orb(z, y2):
            tab.append(ident)
            continue
        row = next(pi for pi, rho in H if any(in_orb(rho[r], z) for r in reps))
        tab.append(row)
    assert all(l3_check(L, y2, reps, tab, z) for z in range(84))
    trivial = [r for r in reps if orb(r) in dist]
    return {"s": s, "pairs": L, "G_order": len(Gs), "y2": y2, "y2_pair": PAIRS[y2],
            "H_order": len(H), "class_sizes": [len(cl) for cl in classes], "reps": reps,
            "reps_pairs": [PAIRS[r] for r in reps], "reps_on_distinguished_orbits": trivial,
            "tab": tab}


def lean_fin(v):
    return f"⟨{v}, by decide⟩"


def gen():
    G = group()
    assert len(G) == 645120
    summary = []
    for s in SUBCASES:
        nf = normal_form(G, s)
        print(f"def y2s{s} : Fin 84 := {lean_fin(nf['y2'])}")
        print(f"def reps3s{s} : List (Fin 84) := [" +
              ", ".join(lean_fin(r) for r in nf["reps"]) + "]")
        print(f"def tab3s{s} : List (List Nat) :=")
        rows = [("[" + ", ".join(map(str, row)) + "]") for row in nf["tab"]]
        print("  [" + ",\n  ".join(rows) + "]")
        print()
        summary.append({k: v for k, v in nf.items() if k != "tab"})
    print("/- summary", file=sys.stderr)
    print(json.dumps(summary, indent=1), file=sys.stderr)
    print("-/", file=sys.stderr)


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 22), b""):
            h.update(chunk)
    return h.hexdigest()


def validate(d, parent_sha_file, out_dir):
    parents = {}
    for line in open(parent_sha_file):
        t = line.split()
        if len(t) == 2:
            parents[t[1]] = t[0]
    os.makedirs(out_dir, exist_ok=True)
    shas, tails = [], []
    for name in sorted(os.listdir(d)):
        if not (name.startswith("Z2_c2_s") and "_y" in name and name.endswith(".cnf")):
            continue
        path = os.path.join(d, name)
        parent = name.split("_y")[0] + ".cnf"
        with open(path, "rb") as f:
            data = f.read()
        nl = data.index(b"\n")
        hp = data[:nl].split()
        assert hp[:2] == [b"p", b"cnf"] and len(hp) == 4, data[:nl]
        nvars, ncl = int(hp[2]), int(hp[3])
        assert data.endswith(b"\n")
        cut = data.rindex(b"\n", 0, data.rindex(b"\n", 0, len(data) - 1))
        last2 = data[cut + 1:-1].split(b"\n")
        assert len(last2) == 2
        parent_bytes = b"p cnf %d %d\n" % (nvars, ncl - 2) + data[nl + 1:cut + 1]
        parent_sha = hashlib.sha256(parent_bytes).hexdigest()
        full = hashlib.sha256(data).hexdigest()
        ok = parents.get(parent) == parent_sha
        y2 = int(name.split("_y")[1].split("_r")[0])
        r = int(name.split("_r")[1].split(".")[0])
        want = [b"%d 0" % xvar(y2, r), b"%d 0" % xvar(y2, FLIP[r])]
        assert last2 == want, (name, last2, want)
        shas.append(f"{full}  {name}")
        tails.append(f"{name} parent={parent} parent_sha256={parent_sha} "
                     f"parent_match={'yes' if ok else 'NO'} header='p cnf {nvars} {ncl}' "
                     f"units={last2[0].decode()}|{last2[1].decode()}")
        print(tails[-1])
        if not ok:
            raise SystemExit(f"parent mismatch for {name}")
    with open(os.path.join(out_dir, "cnf3_sha256.txt"), "a") as f:
        f.write("\n".join(shas) + "\n")
    with open(os.path.join(out_dir, "tails.txt"), "a") as f:
        f.write("\n".join(tails) + "\n")


def rebuild(parent, y2, r, out):
    with open(parent, "rb") as f:
        data = f.read()
    nl = data.index(b"\n")
    hp = data[:nl].split()
    assert hp[:2] == [b"p", b"cnf"] and len(hp) == 4 and data.endswith(b"\n")
    with open(out, "wb") as f:
        f.write(b"p cnf %d %d\n" % (int(hp[2]), int(hp[3]) + 2))
        f.write(data[nl + 1:])
        f.write(b"%d 0\n%d 0\n" % (xvar(y2, r), xvar(y2, FLIP[r])))


if __name__ == "__main__":
    if sys.argv[1:2] == ["gen"]:
        gen()
    elif sys.argv[1:2] == ["validate"] and len(sys.argv) == 5:
        validate(sys.argv[2], sys.argv[3], sys.argv[4])
    elif sys.argv[1:2] == ["rebuild"] and len(sys.argv) == 6:
        rebuild(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5])
    else:
        raise SystemExit(__doc__)
