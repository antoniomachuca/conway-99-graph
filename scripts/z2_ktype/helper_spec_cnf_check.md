# Helper spec H4: manifest and K-unit check of the 29 K-type CNFs (B1, hZ2 prompt 25 §5)

Section 0 of `scripts/z2_ktype/helper_spec_witness_table.md` (location and shared rules) applies
unchanged. Read it first.

```
cd "/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes"
```

Files you may create: `scripts/z2_ktype/check_ktype_cnfs.py` and
`scripts/z2_ktype/logs/cnf_manifest.md`. Do not edit any other file. The CNF directory
`DIR = /Users/antoniomachuca/conway_scratch/z2_ktype_20261029` is read-only for you. No SAT
solver, no drat-trim, no Lean or lake runs. Python only through the run_child wrapper. The
script reads about 1 GB, so stream files in blocks (for example 1 MiB with hashlib) and keep
each wrapper call under 280 s. Add `--range A B` (process r in A..B-1) so the work can be split
over several calls.

## Input (written by `lake exe z2cnfktype DIR`)

- `Z2K_base.cnf`, `cut_tail.cnf`: clause lines, no header.
- `Z2K_rNN_units.cnf` (NN = 00..28): clause lines, no header.
- `Z2K_rNN.cnf`: DIMACS, header `p cnf V C` then clause lines.
- The exporter's stdout, saved by the B1 worker as `DIR/export_stdout.txt`. Each line reads
  `wrote PATH  p cnf V C  K [e1, e2, ...]  units U`.

## Checks (each one an assert; on failure print the reason and exit 1)

1. For each r: `Z2K_rNN.cnf` is byte-identical to `header + base + cut_tail + units`, where header
   is its own first line including the newline. Compare by streaming, not by loading 36 MB
   strings twice.
2. The header's C equals the line count of base + cut_tail + units. V is the same for all 29 files.
3. K-units. Mirror these Lean definitions:
   - `xvar(y, z) = 1 + y*84 + z` if `y <= z`, else `1 + z*84 + y` (Conway/Z2CNF.lean).
   - `repTab` (42 entries) and `orbTab` (84 entries): copy them from Conway/Z2Quotient.lean
     (lines 50-60) by parsing that file. `rep(o) = repTab[o] % 84`.
   - `flip84(y)` = the unique `y' != y` with `orbTab[y'] == orbTab[y]`. Assert that every orbit has
     exactly two elements.
   - `lo(c) = 2c`, `hi(c) = 2c + 1` for c in 0..20; `ka(c) = xvar(rep(lo c), rep(hi c))` and
     `kb(c) = xvar(rep(lo c), flip84(rep(hi c)))`.
   - `repTab` of Conway/Z2KTypeDefs.lean (29 rows of 21 `true`/`false`): parse it the same way.
   For each r, the units file must hold exactly, in order for c = 0..20, the two lines `ka(c) 0`
   and `kb(c) 0` if bit c of row r is true, and the one line `-ka(c) -kb(c) 0` if it is false.
   Also check that the `K [...]` list in export_stdout.txt equals the set bits of row r, and that
   U equals the number of unit lines.
4. The 29 K-type rows are pairwise distinct, and their edge counts appear in non-decreasing order.

## Output

- `scripts/z2_ktype/logs/cnf_manifest.md`: a Markdown table with one row per file (the 29 full
  files, then `Z2K_base.cnf`, `cut_tail.cnf` and the 29 units files). Columns: file, `p cnf`
  header (full files only), clause lines, bytes, sha256, K edge list (full files only).
- Stdout: the same table, then `ALL CHECKS PASSED`.
- Deliverables in the worker_done report: the raw stdout/stderr and exit code of every wrapper call.
  No interpretation and no status labels.
