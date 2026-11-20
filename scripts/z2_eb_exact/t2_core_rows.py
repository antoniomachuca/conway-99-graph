"""T2 case 0: map drat-trim core clauses back to generating rows.  Data tool only."""
import hashlib, json, os, sys
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "z2_c3b"))
sys.path.insert(0, os.path.join(HERE, "..", "z2_cutting_planes"))
import two_anchor_cnf as tac  # noqa: E402

OUT = os.path.expanduser("~/conway_scratch/eb_exact_p44/t2core")
os.makedirs(OUT, exist_ok=True)
REF = os.path.expanduser("~/conway_scratch/c3b_20261104/t2/case0.cnf")
CORE = os.path.expanduser("~/conway_scratch/c3b_20261104/t2/case0.core")

rows, stars, info = tac.rebuild_closed_star_case(0, seed=9)
enc = tac.HybridPBEncoder(rows.nvar)
nrows = len(rows.fam)
ranges = []
labels = []
for r in range(nrows):
    labels.append(f"{rows.fam[r]} {rows.note[r] if r < len(rows.note) else ''}".strip())
    lits = []
    neg = 0
    for c, v in zip(rows.cols[r], rows.vals[r]):
        if v == 1:
            lits.append(c + 1)
        elif v == -1:
            lits.append(-(c + 1)); neg += 1
        else:
            raise ValueError(v)
    lo = len(enc.clauses)
    enc.encode_sum_eq(lits, rows.rhs[r] + neg)
    ranges.append((lo, len(enc.clauses)))
nvars = enc.next_var - 1
clauses = enc.clauses
print("nvars", nvars, "clauses", len(clauses), flush=True)

path = os.path.join(OUT, "case0_reenc.cnf")
h = hashlib.sha256()
with open(path, "w", encoding="ascii") as f:
    f.write(f"p cnf {nvars:10d} {len(clauses):10d}\n")
    for cl in clauses:
        f.write(" ".join(map(str, cl)) + " 0\n")
with open(path, "rb") as f:
    while ch := f.read(1 << 20):
        h.update(ch)
sha_new = h.hexdigest()
hr = hashlib.sha256()
with open(REF, "rb") as f:
    while ch := f.read(1 << 20):
        hr.update(ch)
sha_ref = hr.hexdigest()
match = sha_new == sha_ref
print("sha_new", sha_new, "sha_ref", sha_ref, "match", match, flush=True)
if not match:
    print("MISMATCH: stopping"); sys.exit(2)
os.remove(path)

idx = defaultdict(list)
for r, (lo, hi) in enumerate(ranges):
    for i in range(lo, hi):
        idx[tuple(sorted(clauses[i]))].append(r)
del clauses

core_total = matched = unmatched = multi = 0
core_per_row = Counter()
with open(CORE) as f:
    for line in f:
        if not line.strip() or line[0] in "cp":
            continue
        cl = tuple(sorted(int(x) for x in line.split() if x != "0"))
        core_total += 1
        rs = idx.get(cl)
        if rs is None:
            unmatched += 1; continue
        matched += 1
        urs = set(rs)
        if len(urs) > 1:
            multi += 1
        for r in urs:
            core_per_row[r] += 1
print("core", core_total, "matched", matched, "unmatched", unmatched, "multi", multi)

perrow = [[r, labels[r], core_per_row.get(r, 0), ranges[r][1] - ranges[r][0]] for r in range(nrows)]
def group(keyf):
    t = defaultdict(lambda: [0, 0, 0, 0])
    for r, lab, c, tot in perrow:
        e = t[keyf(r, lab)]
        e[0] += 1; e[1] += (c > 0); e[2] += c; e[3] += tot
    return {k: dict(rows=v[0], rows_in_core=v[1], core_clauses=v[2], total_clauses=v[3]) for k, v in t.items()}
fam = group(lambda r, l: rows.fam[r])
tok1 = group(lambda r, l: l.split()[0] if l.split() else "")
tok2 = group(lambda r, l: " ".join(l.split()[:2]))
print("FAMILY rows rows_in_core core_clauses total_clauses")
for k, v in fam.items():
    print(k, v["rows"], v["rows_in_core"], v["core_clauses"], v["total_clauses"])
print("FIRST TOKEN"); [print(k, v) for k, v in tok1.items()]
print("FIRST TWO TOKENS"); [print(k, v) for k, v in tok2.items()]
for key in ("x01", "cross_symm"):
    for k, v in fam.items():
        if key in k:
            print("SPECIAL", key, k, "rows", v["rows"], "in_core", v["rows_in_core"])
notin = [[r, l, tot] for r, l, c, tot in perrow if c == 0]
json.dump(dict(sha256_match=match, sha256=sha_new, core_total=core_total, matched=matched,
               unmatched=unmatched, multi_row=multi, per_row=perrow, per_family=fam,
               by_first_token=tok1, by_first_two_tokens=tok2, rows_not_in_core=notin),
          open(os.path.join(OUT, "case0_core_rows.json"), "w"))
print("rows not in core", len(notin), "wrote json")
