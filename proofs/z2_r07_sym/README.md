# proofs/z2_r07_sym: certificates for K-type r07

This directory holds the evidence for the 18,404 cube refutations behind
`Matrix99.Z2Block.R07Sym.no_r07`. The full record is
`docs/hz2_paths/75_r07_symmetry_tree.md`.

**Status**

- **The 18,404 cube CNFs:** PROVED at CNF scope. Each solver log ends with `s UNSATISFIABLE` and drat-trim reports `s VERIFIED`.
- **The Lean bridge:** PROVED (choice-free) as an implication, with axioms `[propext, Quot.sound]`.
- **hZ2:** PENDING. Types r00–r06 are open.

## Contents

| File | What it is |
|---|---|
| `run_r07_proved.py`, `run_r07_proved.log` | Campaign for the bk0 tree. It writes cube CNFs as header + base + units, runs CaDiCaL and Kissat, then drat-trim |
| `r07_finish.py`, `r07_finish.log` | Resume after the d3 crash. It reuses verified leaves and re-solves the 5 hard d3 leaves. The run ended `[DONE] verified_leaves=18366, folded=3` |
| `r07_proved_spec.json` | bk0/bk1/bk2 literal sets and the x0 groups used by the campaign |
| `MANIFEST_R07_PROVED.tsv.xz` | One row per bk0-tree leaf, plus bk1 and bk2. Columns: solver, times, DRAT bytes, DRAT sha256 and the cube literals (without the bk0 prefix) |
| `SHA256SUMS.xz` | sha256 of the base CNF parts, bk1/bk2 DRATs, tree JSON, manifest and all `drat/*.drat` of the bk0 tree |
| `r07_bk0_tree.json.xz` | The final bk0 tree with per-leaf solver data |
| `bk1_*.log`, `bk2_*.log` | Solve and drat-trim logs of the two single-cube types bk1 and bk2 |
| `bkt_cubes.json`, `run_bkt.py`, `run_bkt.log` | The 36 B_K stage cubes (16 full reps, 20 all-negative leaves) and their run. Every result line is `ok: True` and carries its DRAT sha256 |
| `SHA256SUMS_bkt` | sha256 of the bkt inputs, logs, audit files and the 36 bkt DRATs |
| `r07_cubes_lean.txt.xz` | `r07Cubes` as written by `lake env lean --run Z2R07SymTxt.lean` |
| `audit_r07_sym.py`, `audit_r07_sym_sha.log` | Audit of the Lean cube list against the solved cubes and their logs, with every DRAT sha256 checked against the manifest. Result: `bad 0` |

The base CNF parts were exported fresh with `lake exe z2cnfktype2`. Their sha256 equal the
omarchy files:

| File | sha256 |
|---|---|
| `Z2K_base.cnf` | `d7650c89f663bac059b44380380743ea929077099f4e661094515240a00fe013` |
| `cut_tail_v2.cnf` | `9acfe0de52b4841edffeccdffc1612ff0c6169cdebf0e9fd865b77642387fdc0` |
| `Z2K2_r07_units.cnf` | `32efa900029687cb6596c7361509cb15b4867daf9aafb6f4e1447a06d33affab` |

## Large files (not in the repository)

These are on omarchy, under `~/conway_kit/r07_proved_20261120/`:

- `drat/` holds 28 GB of DRAT proofs.
- `logs/` holds 220 MB of per-leaf solve and trim logs.

To rebuild a cube CNF, take the three base parts above in order and append one unit clause per
literal of the cube line. The header is `p cnf 963144 <clauses>`.
