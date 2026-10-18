"""Track F: independent check of the 32 third-level exports of fb35ded.

Inputs: a directory with the 32 children (lake exe z2cnf3), a directory with the 23 parents
(lake exe z2cnf2), B's cnf3_sha256.txt and the baseline proofs/z2_cases/cnf_sha256.txt.
The unit literals are the ones printed by the Lean kernel in Z2Cases3_fb35ded.out.txt
(`#eval ... .drop`), copied below, not recomputed from B's Python formula.
"""
import hashlib
import sys
from pathlib import Path

UNITS = {  # (s, y2, r): (a, b) from the Lean #eval
    (2, 3, 0): (4, 266), (2, 3, 2): (172, 268), (2, 3, 4): (257, 270), (2, 3, 5): (258, 269),
    (2, 3, 6): (259, 272), (2, 3, 24): (277, 288), (2, 3, 26): (279, 290),
    (2, 3, 28): (281, 292), (2, 3, 44): (297, 306), (2, 3, 45): (298, 305),
    (2, 3, 46): (299, 308), (2, 3, 60): (313, 320), (2, 3, 72): (325, 330),
    (6, 7, 0): (8, 602), (6, 7, 2): (176, 604), (6, 7, 6): (512, 608), (6, 7, 8): (597, 610),
    (6, 7, 24): (613, 624), (6, 7, 28): (617, 628), (6, 7, 30): (619, 630),
    (6, 7, 44): (633, 642), (6, 7, 45): (634, 641), (6, 7, 46): (635, 644),
    (6, 7, 48): (637, 646), (6, 7, 72): (661, 666), (6, 7, 80): (669, 672),
    (45, 72, 0): (73, 1165), (45, 72, 2): (241, 1333), (45, 72, 6): (577, 1669),
    (45, 72, 10): (913, 2005), (45, 72, 73): (6122, 6125), (45, 72, 74): (6123, 6128),
}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def table(p):
    out = {}
    for line in Path(p).read_text().split("\n"):
        f = line.split()
        if len(f) >= 2:
            out[Path(f[-1]).name] = f[0]
    return out


def main(d3, d2, b_sha, base_sha):
    b_tab, base_tab = table(b_sha), table(base_sha)
    bad = 0
    for s in (2, 6, 45):
        pname = f"Z2_c2_s{s}.cnf"
        parent = (Path(d2) / pname).read_bytes()
        ph = sha(parent)
        ok = ph == base_tab.get(pname)
        print(f"parent {pname} sha256 {ph} matches baseline table: {ok}")
        bad += not ok
        head, rest = parent.split(b"\n", 1)
        hf = head.split()
        assert hf[:2] == [b"p", b"cnf"], head
        for (s2, y2, r), (a, b) in sorted(UNITS.items()):
            if s2 != s:
                continue
            cname = f"Z2_c2_s{s}_y{y2}_r{r}.cnf"
            child = (Path(d3) / cname).read_bytes()
            exp = (b"p cnf %s %d\n" % (hf[2], int(hf[3]) + 2)) + rest + b"%d 0\n%d 0\n" % (a, b)
            ch = sha(child)
            c1, c2 = child == exp, ch == b_tab.get(cname)
            print(f"  {cname} {ch} parent+units: {c1} matches B table: {c2}")
            bad += (not c1) + (not c2)
    others = sorted(set(b_tab) - {f"Z2_c2_s{s}_y{y}_r{r}.cnf" for (s, y, r) in UNITS})
    print("B table entries without a Lean triple:", others)
    print("mismatches:", bad)
    return 1 if bad or others else 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:5]))
