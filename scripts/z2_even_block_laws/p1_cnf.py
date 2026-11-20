"""Fix-point literals and the H / Hm / Hn CNFs for prompt 46, part 1.  EXPLORED.

  python3 -I -B p1_cnf.py build OUTDIR [VARIANT]
  python3 -I -B p1_cnf.py selftest PKL [LO:HI]

fix_lit(B, p, x) is a literal L <-> "x in Fix_p": there is a point y with y//2 not in
{p//2, x//2} such that X(F(p,x), F(p,y)) and X(F(p,x), F(p^1, y^1)).  The literal is
defined from the AND variables a_y, so it is a definition, not an assumption.

selftest checks L against the control's star maps: mu[p][x] == nu[p][x].
build writes H, Hm, Hn (fixed-point units plus the TURN clause in the two variants).
"""
import hashlib
import json
import os
import pickle
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "z2_even_block"))
from local_cnf import Builder  # noqa: E402
from control_check import control_val  # noqa: E402

FAMS = "PT,LM:0,LM:2,LMX:0:2,G:0:1,BLK:0,BLK:2"
KSPEC = "0-1,!0-2,!0-3,!0-4,!0-5,!0-6"


def fix_lit(B, p, x):
    memo = B.__dict__.setdefault("fix_memo", {})
    if (p, x) in memo:
        return memo[(p, x)]
    saved = B.cur
    B.cur = f"FIX {p} {x}"
    a_list = []
    for y in range(B.m * 2):
        # y = x' is allowed (a twin line: mu_p x = x' = nu~_p x); corrected after the first
        # selftest, which excluded the whole line of x and missed every K-line Fix point.
        if y // 2 == p // 2 or y == x:
            continue
        a = B.and_(B.X(B.F(p, x), B.F(p, y)), B.X(B.F(p, x), B.F(p ^ 1, y ^ 1)))
        if a != -1:
            a_list.append(a)
    value = None
    if B.val is not None:
        value = any(B.lv(a) for a in a_list)
    L = B.new(value)
    B.clause([-L] + a_list, f"FIX {p} {x}")
    for a in a_list:
        B.clause([L, -a], f"FIX {p} {x}")
    B.cur = saved
    memo[(p, x)] = L
    return L


def build_variant(name):
    B = Builder(7)
    B.build(FAMS)
    B.kspec(KSPEC)
    B.cur = "HALF"
    B.clause([fix_lit(B, 0, 4)])
    B.clause([-fix_lit(B, 0, 5)])
    if name == "Hm":
        B.clause([fix_lit(B, 4, 1)], "TURN")
    elif name == "Hn":
        B.clause([-fix_lit(B, 4, 1)], "TURN")
    elif name != "H":
        raise ValueError(name)
    return B


def cmd_build(outdir, only=None):
    os.makedirs(outdir, exist_ok=True)
    for name in ["H", "Hm", "Hn"]:
        if only and name != only:
            continue
        B = build_variant(name)
        meta = {"m": 7, "fams": FAMS, "kspec": KSPEC, "variant": name,
                "nvars": B.nv, "nx": B.nx, "nclauses": len(B.cls), "nands": len(B.ands)}
        stem = os.path.join(outdir, name)
        B.write(stem, meta)
        print(json.dumps(meta))
        with open(stem + ".cnf", "rb") as fh:
            print(f"sha256 {name}.cnf {hashlib.sha256(fh.read()).hexdigest()}")
        sys.stdout.flush()


def cmd_selftest(path, rng=None):
    C = pickle.load(open(path, "rb"))
    lo, hi = (0, len(C))
    if rng:
        lo, hi = map(int, rng.split(":"))
    per = {}
    for i in range(lo, min(hi, len(C))):
        c = C[i]
        g = c["graph"]
        s = per.setdefault(g, {"invs": 0, "agree": 0, "disagree": 0, "fix_m1": 0,
                               "fix_m2": 0, "viol": 0, "bad": 0, "points": 0})
        B0 = Builder(c["m"])
        val, bad = control_val(B0, c)
        B = Builder(c["m"], val=val)
        s["invs"] += 1
        s["bad"] += bad
        for p in range(2 * c["m"]):
            for x in range(2 * c["m"]):
                if x // 2 == p // 2:
                    continue
                L = fix_lit(B, p, x)
                m1 = bool(B.lv(L))
                m2 = bool(c["mu"][p][x] == c["nu"][p][x])
                s["points"] += 1
                s["agree"] += m1 == m2
                s["disagree"] += m1 != m2
                s["fix_m1"] += m1
                s["fix_m2"] += m2
        s["viol"] += sum(B.viol.values())
        print(f"inv {i} {g} m={c['m']} {json.dumps(s, sort_keys=True)}", flush=True)
    print("SUMMARY range", lo, min(hi, len(C)))
    for g, s in per.items():
        print(f"{g} " + " ".join(f"{k}={v}" for k, v in sorted(s.items())))


def main():
    if len(sys.argv) < 3:
        print(__doc__)
        return 2
    mode = sys.argv[1]
    if mode == "build":
        cmd_build(sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else None)
    elif mode == "selftest":
        cmd_selftest(sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else None)
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
