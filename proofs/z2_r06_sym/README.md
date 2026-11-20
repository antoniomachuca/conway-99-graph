# proofs/z2_r06_sym: certificates for K-type r06

This directory holds the evidence for the 151 cube refutations behind
`Matrix99.Z2Block.R06Cert.no_r06`. The full record is
`docs/hz2_paths/76_r06_levelled_certificate.md`.

**Status**

- **The 151 cube CNFs:** PROVED at CNF scope. Each solver log ends with `s UNSATISFIABLE` and drat-trim reports `s VERIFIED`.
- **The Lean bridge:** `no_r06` and `noInvolution_of_ktype_mixed_r06_r07` are PROVED (choice-free) as implications, with axioms `[propext, Quot.sound]`.
- **hZ2:** PENDING. Types r00–r05 are open.

## Contents

| File | What it is |
|---|---|
| `r06.json` | Final certificate state written by `scripts/ktype_sym/ktsym.py`: group sequence, x-orbits, the 217 reps of the 26 levels (151 `drat`, 66 `expanded`) and the stages. `scripts/ktype_sym/gen_cert.py` turns it into `Conway/Z2R06Cert*.lean` |
| `res_r06.jsonl` | One line per solve (216 lines: 151 `ok: true` with DRAT size and sha256, 65 triage timeouts at T = 120 s, which were then expanded) |
| `drive_r06.log` | Level-by-level log of `scripts/ktype_sym/drive.py 6 …`, ending `[DONE] r06: every rep killed` (2026-11-20 20:06) |
| `r06_logs.tar.xz` | All 367 per-leaf solve and trim logs (`r06/logs/` on omarchy, 2.9 MB unpacked) |
| `SHA256SUMS_drat` | sha256 of the 151 DRAT files, recomputed on omarchy on 2026-11-20 at 23:27 |
| `r06_cubes_lean.txt` | `r06Cubes` as written by `lake env lean --run Z2R06CertTxt.lean` |
| `audit_r06_sha.log` | `scripts/ktype_sym/audit_cert.py 6 r06_cubes_lean.txt --sha` on omarchy: `lean cubes 151, drat reps 151, bad 0` |
| `reaudit_mac.txt` | The same audit repeated on the Mac from the files in this directory: Lean cubes equal the drat reps as a set, every solve log has `s UNSATISFIABLE`, every trim log `s VERIFIED`, and every DRAT sha256 in `SHA256SUMS_drat` equals the one recorded at solve time. Result: `bad 0` |
| `export_sha256.txt` | sha256 of the base CNF parts from a fresh `lake exe z2cnfktype2` on the Mac (2026-11-20) |
| `lean/build_Z2R06Cert.log`, `lean/build_Z2R06R07Hook.log` | `lake build` of the two targets under the 300 s / 2 GiB wrapper, with the `#print axioms` lines |
| `lean/r06_negctl.lean`, `lean/r06_negctl.log` | Negative controls, run with `lake env lean`. A permutation that breaks the matching fails `permGood`. Replacing table entry 1 by the identity fails level 0. Checking level 0 against level 2 fails. Replacing entry 0 by entry 1 fails level 12. All four mutated checks evaluate to `false` in the kernel, and the unmutated level-0 check to `true`. The log is empty because the run had no errors |
| `lean/harness_check.log` | The same file with the unmutated check claimed `= false`: Lean reports the error, so an empty log above is not a silent skip |

Solver: CaDiCaL 2.1.3 (`~/conway_kit/tools/cadical2`), run through
`proofs/z2_r07_sym/run_r07_proved.py` (`run_solve_and_verify`; the omarchy copy has the same
sha256 as the committed one), then drat-trim. Only results with `s VERIFIED` were counted
(the RAM fault of 2026-10-22 makes unverified results worthless).

The base CNF parts are the same files as for r07. Their sha256 match the omarchy files:

| File | sha256 |
|---|---|
| `Z2K_base.cnf` | `d7650c89f663bac059b44380380743ea929077099f4e661094515240a00fe013` |
| `cut_tail_v2.cnf` | `9acfe0de52b4841edffeccdffc1612ff0c6169cdebf0e9fd865b77642387fdc0` |
| `Z2K2_r06_units.cnf` | `5a608fd9b115c1cac123adf395ea0473881cf663e432293a1fdd825a1e486127` |

## Large files (not in the repository)

These are on omarchy, under `~/conway_kit/ktype_sym_20261120/r06/`:

- `drat/` holds the 151 DRAT proofs (1.6 GiB). Their hashes are in `SHA256SUMS_drat`.

To rebuild a cube CNF, take the three base parts above in order and append one unit clause per
literal of the cube line. The header is `p cnf 963144 <clauses>`.
