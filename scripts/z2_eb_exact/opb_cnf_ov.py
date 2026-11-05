"""OPB of equalities -> DIMACS CNF, orbit-value encoding (prompt 44 §5.1).  EXPLORED tool.

  python3 -I -B opb_cnf_ov.py IN.opb OUT.cnf

Orbits are the rows labelled '*orbit' in IN.opb.labels.json if it exists, else the leading rows with all coefficients +1 and rhs 1 that partition the variables
(selftest.orbits).  They are encoded flat, as in opb_cnf.py, so each orbit has exactly one
chosen option.  For every other row r and orbit o, group the terms of r inside o by coefficient
c in {-1, 1, 2}.  A group of one variable is used as is; a larger group G gets an indicator
y <-> OR(G), clauses (-x v y) for x in G and (-y v OR G).  Under one option per orbit,
sum_{v in o} c_v x_v = sum_c c * y_c, so the row becomes  sum_o sum_c c * y_{o,c} = rhs,
encoded by HybridPBEncoder.encode_sum_eq after the same {-1, 2} rewriting as opb_cnf.py.
OUT.cnf.map.json: as opb_cnf.py; a row's clause range includes its indicator clauses.
"""
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "z2_c3b"))
from opb_cnf import read_opb, row_lits  # noqa: E402
from selftest import orbits  # noqa: E402
from two_anchor_cnf import HybridPBEncoder  # noqa: E402


def convert(opb, out):
    nvars, rows = read_opb(opb)
    lab = opb + ".labels.json"
    if os.path.exists(lab):  # multi-anchor OPB (make_n3_opb.py): orbit rows by label
        labels = json.load(open(lab))
        orow = [r for r, t in enumerate(labels) if t.split()[0].endswith("orbit")]
        orb = [[v for _, v in rows[r][0]] for r in orow]
        assert all(rows[r][1] == 1 and all(c == 1 for c, _ in rows[r][0]) for r in orow)
        seen = [v for o in orb for v in o]
        assert len(seen) == len(set(seen)) == nvars
    else:
        orb = orbits(nvars, rows)
        orow = list(range(len(orb)))
    norb, orow = len(orb), set(orow)
    where = {v: i for i, o in enumerate(orb) for v in o}
    enc = HybridPBEncoder(nvars)
    ranges, ncl, nind = [], 0, 0
    with open(out, "w", encoding="ascii") as fh:
        fh.write(" " * 28 + "\n")
        for r, (terms, rhs) in enumerate(rows):
            v0 = enc.next_var
            if r in orow:
                lits, k = row_lits(terms, rhs)
            else:
                groups = {}
                for c, v in terms:
                    groups.setdefault((where[v], c), []).append(v)
                new_terms = []
                for (o, c), g in sorted(groups.items()):
                    if len(g) == 1:
                        y = g[0]
                    else:
                        y = enc.new_var()
                        nind += 1
                        for x in g:
                            enc.clauses.append([-x, y])
                        enc.clauses.append([-y] + g)
                    new_terms.append((c, y))
                lits, k = row_lits(new_terms, rhs)
            enc.encode_sum_eq(lits, k)
            for cl in enc.clauses:
                fh.write(" ".join(map(str, cl)) + " 0\n")
            ranges.append([ncl, ncl + len(enc.clauses), v0, enc.next_var])
            ncl += len(enc.clauses)
            enc.clauses = []
    ntot = enc.next_var - 1
    with open(out, "r+", encoding="ascii") as fh:
        fh.write(f"p cnf {ntot:10d} {ncl:10d}")
    h = hashlib.sha256()
    with open(out, "rb") as fh:
        while chunk := fh.read(1 << 20):
            h.update(chunk)
    info = {"opb": os.path.abspath(opb), "cnf": os.path.abspath(out), "encoding": "orbit-value",
            "nvars_orig": nvars, "orbits": norb, "indicators": nind, "nvars_total": ntot,
            "nclauses": ncl, "nrows": len(rows), "sha256": h.hexdigest(), "rows": ranges,
            "row_format": "[clause_lo, clause_hi, auxvar_lo, auxvar_hi)"}
    with open(out + ".map.json", "w") as fh:
        json.dump(info, fh)
    return info


if __name__ == "__main__":
    i = convert(sys.argv[1], sys.argv[2])
    print({k: v for k, v in i.items() if k != "rows"})
