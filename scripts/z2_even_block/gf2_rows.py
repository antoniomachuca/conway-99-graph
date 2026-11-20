"""GF(2) reading of a local_cnf.py system.  EXPLORED tool.

  python3 -I gf2_rows.py M FAMILIES KSPEC [REGEX ...]

Rebuilds the system of local_cnf.py and reads every exact row "#true(lits) = d" as the GF(2)
equation sum(lits) = d, a negated literal counting as 1 + x.  The positive K units and the G1
units fix variables; a product AND(a, b) with a factor fixed to 0 is 0, with a factor fixed to 1
it is the other factor.  Products are otherwise free variables (linearization).  With REGEX
arguments only the rows whose tag fullmatches one of them are kept.

Prints the rank and, if the equations are inconsistent, a certificate: a set of rows whose sum is
0 = 1, by family, with its tags.  Consistency mod 2 says nothing about the integer system.
"""
import collections
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from local_cnf import Builder  # noqa: E402


class Recorder(Builder):
    def __init__(self, m):
        super().__init__(m)
        self.rows = []
        self.units = []
        self.depth = 0

    def exactly(self, lits, d):
        if self.depth == 0:
            self.rows.append((self.cur, list(lits), d))
        self.depth += 1
        super().exactly(lits, d)
        self.depth -= 1

    def clause(self, lits, tag=None):
        tag = tag or self.cur
        if self.depth == 0 and len(lits) == 1 and tag and tag.split()[0] in ("K", "G1"):
            self.units.append((tag, lits[0]))
        super().clause(lits, tag)


def fixed_values(B):
    val = {1: True}
    for _, l in B.units:
        val[abs(l)] = l > 0
    defs = {y: (a, b) for (a, b), y in B.ands.items()}
    alias = {}
    changed = True
    while changed:
        changed = False
        for y, (a, b) in defs.items():
            if y in val or y in alias:
                continue
            ra, rb = resolve(a, val, alias), resolve(b, val, alias)
            if ra is False or rb is False:
                val[y] = False
            elif ra is True and rb is True:
                val[y] = True
            elif ra is True:
                alias[y] = rb
            elif rb is True:
                alias[y] = ra
            else:
                continue
            changed = True
    return val, alias


def resolve(l, val, alias):
    """l as True, False, or a signed free variable."""
    sign = l > 0
    v = abs(l)
    while v in alias:
        a = alias[v]
        sign = sign == (a > 0)
        v = abs(a)
    if v in val:
        return val[v] == sign
    return v if sign else -v


def main():
    m, fams, kspec = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    pats = [re.compile(p) for p in sys.argv[4:]]
    B = Recorder(m)
    B.build(fams)
    B.kspec(kspec)
    val, alias = fixed_values(B)
    eqs = []
    for tag, lits, d in B.rows:
        if pats and not any(p.fullmatch(tag) for p in pats):
            continue
        mask, rhs = 0, d & 1
        for l in lits:
            r = resolve(l, val, alias) if l not in (1, -1) else (l == 1)
            if r is True:
                rhs ^= 1
            elif r is False:
                continue
            else:
                if r < 0:
                    rhs ^= 1
                mask ^= 1 << abs(r)
        eqs.append((tag, mask, rhs))
    pivots = {}
    cert = None
    for i, (tag, mask, rhs) in enumerate(eqs):
        comb = 1 << i
        while mask:
            top = mask.bit_length() - 1
            if top not in pivots:
                pivots[top] = (mask, rhs, comb)
                break
            pm, pr, pc = pivots[top]
            mask ^= pm
            rhs ^= pr
            comb ^= pc
        else:
            if rhs:
                cert = comb
                break
    print(f"rows {len(eqs)}  rank {len(pivots)}  fixed {len(val) - 1}  aliases {len(alias)}")
    if cert is None:
        print("consistent mod 2")
        return
    tags = [eqs[i][0] for i in range(len(eqs)) if cert >> i & 1]
    fam = collections.Counter(t.split()[0] for t in tags)
    print(f"INCONSISTENT mod 2: certificate of {len(tags)} rows {dict(sorted(fam.items()))}")
    for t in sorted(tags):
        print("  " + t)


if __name__ == "__main__":
    main()
