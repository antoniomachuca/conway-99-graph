"""OPB of equalities -> DIMACS CNF, flat encoding (prompt 44 §5.1).  EXPLORED tool.

  python3 -I -B opb_cnf.py IN.opb OUT.cnf

Each row  sum c_j x_j = b  with c_j in {-1, 1, 2} becomes a list of literals, in term order:
  +1 x  -> x ;  -1 x -> -x and b += 1 ;  +2 x -> x, x.
Then HybridPBEncoder.encode_sum_eq (scripts/z2_c3b/two_anchor_cnf.py), the encoder behind the
T2 verdict of note 55, encodes  sum lits = b.  Clauses are streamed to disk row by row.
OUT.cnf.map.json records nvars_orig, per-row clause range [lo, hi) (0-based, header excluded)
and aux-variable range [lo, hi), and the sha256 of OUT.cnf.
"""
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "z2_c3b"))
from two_anchor_cnf import HybridPBEncoder  # noqa: E402


def read_opb(path):
    """Yield (nvars, rows) with rows = list of (terms, rhs), terms = [(coef, col1)] in file order."""
    nvars, rows = None, []
    with open(path) as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            if line.startswith("*"):
                if line.startswith("* #variable="):
                    nvars = int(line.split()[2])
                continue
            assert line.endswith(";"), line[:80]
            left, rhs = line[:-1].split("=")
            tok = left.split()
            terms = []
            for i in range(0, len(tok), 2):
                v = tok[i + 1]
                assert v[0] == "x", v
                terms.append((int(tok[i]), int(v[1:])))
            rows.append((terms, int(rhs)))
    return nvars, rows


def row_lits(terms, rhs):
    lits, k = [], rhs
    for c, v in terms:
        if c == 1:
            lits.append(v)
        elif c == -1:
            lits.append(-v)
            k += 1
        elif c == 2:
            lits += [v, v]
        else:
            raise ValueError(f"coefficient {c} not in {{-1, 1, 2}}")
    return lits, k


def convert(opb, out):
    nvars, rows = read_opb(opb)
    enc = HybridPBEncoder(nvars)
    ranges, ncl = [], 0
    with open(out, "w", encoding="ascii") as fh:
        fh.write(" " * 28 + "\n")  # placeholder, same width as "p cnf %10d %10d"
        for terms, rhs in rows:
            lits, k = row_lits(terms, rhs)
            v0 = enc.next_var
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
    info = {"opb": os.path.abspath(opb), "cnf": os.path.abspath(out), "nvars_orig": nvars,
            "nvars_total": ntot, "nclauses": ncl, "nrows": len(rows), "sha256": h.hexdigest(),
            "rows": ranges, "row_format": "[clause_lo, clause_hi, auxvar_lo, auxvar_hi)"}
    with open(out + ".map.json", "w") as fh:
        json.dump(info, fh)
    return info


if __name__ == "__main__":
    i = convert(sys.argv[1], sys.argv[2])
    print({k: v for k, v in i.items() if k != "rows"})
