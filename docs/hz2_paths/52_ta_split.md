# Note 52: the twin-line split (oL bits) on r00–r07, prompt 40

Prompt: `docs/hz2_paths/prompt_40_ta_split.md`. A teamwork agent ran it on the Mac on 2026-11-05 between 00:36 and 01:47 CET and wrote the first version of this note in the main checkout. Later that day Claude Code checked that version against the logs, corrected it at Antonio's request, and moved it into this worktree together with `scripts/z2_ta_split/`. Section 8 lists the corrections. The first version is kept at `~/conway_scratch/ta_split_20261104/52_ta_split.first_version.md`.

hZ2 is PENDING, and r00–r07 stay open. Nothing in this note refutes a K-type: a B0 instance adds unit clauses that have no Lean bridge.

## 1. Probes

| Probe | Outcome |
|---|---|
| B0 (L = ∅) | Fails for all 8 types: each instance ended `s UNKNOWN` at the 1 h limit, r00 on the Mac (§4.1) and r01–r07 on omarchy (§4.2). |
| B1 (one L base) | Not run. It is due only for a type where B0 passes. |
| T (full patterns) | Not run. It is due only for a type where B0 passes and B1 fails. |

By the decision rule of prompt §2, a probe passes for a type when at least 80% of its instances end `s UNSATISFIABLE` within 1 h of wall time at nice 10 and a DRAT rerun of each of them is VERIFIED. B0 has one instance per type, so it passes for a type only if that instance is refuted and the proof checks.

## 2. Earlier runs

1. The K = ∅ star split at edge 0, in `~/conway_kit/z2_kempty_stars_20261027` on omarchy. It covered 3,132 classes from `scripts/z2_kempty_stars/star_classes.py` on the even-quotient Python CNF `qall_even.cnf` (758,982 variables, 2,955,834 clauses), at 300 s each on 8 workers. 2,048 classes ran and all ended `TIMEOUT` at 72k–135k conflicts. The queue stopped on 2026-10-28 (`status.log` there). No earlier note records this run. EXPLORED.
2. `z2_sparse_eval_20261102` on omarchy, started 2026-11-02 23:50. It runs CaDiCaL 2.1.3 and Kissat 4.0.4 on each plain v1 `Z2K_r00`–`Z2K_r07` (nice 10, DRAT into `proofs/`, no time limit) and ParaFROST on `Z2K_r01` (GPU, nice 0, no proof). No earlier note records it. At 02:24 on 2026-11-05 the 8 Kissat runs were stopped with SIGTERM on Antonio's decision, because their DRAT files would have filled the disk around 16:00 that day. They ended without a verdict, and their 92.2 GiB of proofs were deleted (`status.log` of the run). The 8 CaDiCaL runs and ParaFROST continue. At 02:38 `ps` showed 50.8 h of wall time and 47.2 h of CPU time for each CaDiCaL run. EXPLORED.
3. Earlier runs that fixed `oL` bits: none found. The first version reports a read-only listing of `~/conway_kit/*/` but kept no record of it. On 2026-11-05 a text search of the `.txt`, `.md`, `.sh`, `.py` and `.log` files under `~/conway_kit` for `oL`, `tA e s`, `ta_split` and `twin-line` found only the provenance file of the runs in §4.2.

## 3. Encoding checks

### 3.1 Variable map

`oL e s := Cnf.xl (fv (p0 e) (p0 s)) (fv (p0 e) (p1 s))` (`Conway/Z2CnfCuts3.lean:48`). The agent printed the variables with `#eval` (`~/conway_scratch/ta_split_20261104/eval_oL.lean`, output `eval_oL_output.txt`, sections 1 and 2). Base c = 0..20 is the pair {e1 < e2} in lexicographic order.

| c | {e1, e2} | oL(e1, e2) | oL(e2, e1) | | c | {e1, e2} | oL(e1, e2) | oL(e2, e1) |
|---|---|---|---|---|---|---|---|---|
| 0 | {0,1} | 2 | 13 | | 11 | {2,3} | 3742 | 3749 |
| 1 | {0,2} | 172 | 183 | | 12 | {2,4} | 3912 | 3919 |
| 2 | {0,3} | 342 | 353 | | 13 | {2,5} | 4082 | 4089 |
| 3 | {0,4} | 512 | 523 | | 14 | {2,6} | 4252 | 4259 |
| 4 | {0,5} | 682 | 693 | | 15 | {3,4} | 5102 | 5107 |
| 5 | {0,6} | 852 | 863 | | 16 | {3,5} | 5272 | 5277 |
| 6 | {1,2} | 2042 | 2051 | | 17 | {3,6} | 5442 | 5447 |
| 7 | {1,3} | 2212 | 2221 | | 18 | {4,5} | 6122 | 6125 |
| 8 | {1,4} | 2382 | 2391 | | 19 | {4,6} | 6292 | 6295 |
| 9 | {1,5} | 2552 | 2561 | | 20 | {5,6} | 6802 | 6803 |
| 10 | {1,6} | 2722 | 2731 | | | | | |

Section 3 of the output prints `kTA` for r00–r07, r13, r19 and r27. For r13, r19 and r27 the first 2|K| lines of `Z2K2_rNN_units.cnf` are exactly these positive units (`scripts/z2_ta_split/test_encoding.py`, rerun in this worktree on 2026-11-05: all three tests pass). For r01–r07 the type tails contain them too (§3.3).

### 3.2 Point swap

The prompt asks whether `tA e s` is unchanged by the point swap inside E_e or inside E_s. Section 4 of `eval_oL_output.txt` covers all 42 ordered pairs, and on 2026-11-05 `Z2K_base.cnf` was searched for the clauses that link the swapped literals.

- Swap inside E_s. `Cnf.xl` with its two arguments exchanged is the same literal as `oL e s` in all 42 rows.
- Swap inside E_e. `Cnf.xl (fv (p1 e) (p0 s)) (fv (p1 e) (p1 s))` is a different variable in all 42 rows, for example 1022 for (0, 1). `Z2K_base.cnf` contains both binary clauses of its equivalence with `oL e s` for all 42 pairs (84 clauses; for (0, 1) they are `-2 1022 0` and `-1022 2 0`). This is the flip84 symmetry, which maps fv(p0 e, p0 s) to fv(p1 e, p1 s) and fv(p0 e, p1 s) to fv(p1 e, p0 s).

So only line permutations act on the `oL` bits, and the orbits in §3.5 are orbits of Stab(K) ≤ S₇.

### 3.3 The B0 instances

`scripts/z2_ta_split/generate_b0.py` writes each instance as a header, `Z2K_base.cnf`, `cut_tail_v2.cnf`, the type units, and then the units ¬oL(e1, e2) and ¬oL(e2, e1) for each base outside K, in base order. The parts are in `~/conway_scratch/z2_ktype_v2_20261029`.

- r01–r07. The type units are `Z2K2_rNN_units.cnf`, so the instance is `cnfZ2K2 r` (`Conway/Z2KTypeV2.lean:52`) plus the B0 units.
- r00. The v2 exporter writes no `Z2K2_r00` file (`Z2CnfKTypeV2Txt.lean:34` skips r = 0), because the 12 Z2KE subcases cover K = ∅, but `cnfZ2K2 0` is still defined. Each Z2KE unit file is `typeTail (repTab 0) ++ partUnits c`, and `partUnits` has 4 clauses (`Conway/Z2KEmptySplit.lean:201`). The script takes the first 203 lines of `Z2KE_c0_s2_units.cnf`, which all 12 files share. The r00 instance is therefore `cnfZ2K2 0` plus 42 negative units.

Checks made on 2026-11-05:
- The sha256 of `Z2K_base.cnf` (`d7650c89…e013`, as in note 32) and of `cut_tail_v2.cnf` (`9acfe0de…fdc0`) and of each `Z2K2_rNN_units.cnf` equals `MANIFEST.tsv`. The MANIFEST header followed by base, tail and units hashes to the MANIFEST sha256 of the full `Z2K2_rNN.cnf`.
- Each B0 file is that body followed by the B0 units and nothing else, under the header `p cnf 963144 n`. The B0 units are the negations of the literals in §3.1.
- Each type tail has the binary clause ¬oL(e1, e2) ∨ ¬oL(e2, e1) for every base outside K and the two positive units of every K base. So on a non-K base at most one of the two bits is true (Q ≤ 1).

| r | K | bases in K | type-unit lines | B0 units | clauses |
|---|---|---|---|---|---|
| 00 | ∅ | – | 203 | 42 | 1,910,699 |
| 01 | P₂ | 0 | 204 | 40 | 1,910,698 |
| 02 | P₃ | 0, 6 | 191 | 38 | 1,910,683 |
| 03 | 2P₂ | 0, 11 | 205 | 38 | 1,910,697 |
| 04 | C₃ | 0, 1, 6 | 164 | 36 | 1,910,654 |
| 05 | P₄ | 0, 6, 11 | 178 | 36 | 1,910,668 |
| 06 | P₂+P₃ | 0, 6, 15 | 192 | 36 | 1,910,682 |
| 07 | 3P₂ | 0, 11, 18 | 206 | 36 | 1,910,696 |

The B0 units of each type are in `~/conway_scratch/ta_split_20261104/b0_units/rNN_b0_units.cnf`, and `SHA256SUMS` there holds the header and full sha256 of each instance. To rebuild one, write its header line, then `cat Z2K_base.cnf cut_tail_v2.cnf`, the type units (for r00, `head -203 Z2KE_c0_s2_units.cnf`) and `rNN_b0_units.cnf`. All 8 rebuilds were byte-identical to the instances that ran. The full copies on the Mac were then deleted. `REBUILD.txt` in the same directory gives the rebuild commands, and omarchy keeps the 7 instances it ran in `cnf/` of its run directory.

### 3.4 Zero-conflict screen

`scripts/z2_ta_split/screen_b0.py` ran Kissat 4.0.4 with `--conflicts=0` on each instance, on the Mac without nice, for about 1.5 s each. Every run ended `s UNKNOWN` with exit code 0, 0 decisions and 0 conflicts. Unit propagation from the root finds no conflict. So it forces no `oL` bit of a non-K base to true, and propagation alone empties B0 for no type.

| r | time | propagations |
|---|---|---|
| 00 | 1.47 s | 698,014 |
| 01 | 1.49 s | 644,932 |
| 02 | 1.31 s | 640,414 |
| 03 | 1.32 s | 622,706 |
| 04 | 1.26 s | 654,935 |
| 05 | 1.30 s | 633,384 |
| 06 | 1.29 s | 639,266 |
| 07 | 1.24 s | 521,856 |

The results are in `b0_screening_results.json` in the scratch directory.

### 3.5 Stab(K) orbits on ordered non-K pairs

The representatives are `STAB_K_ORBITS` in `scripts/z2_ta_split/constants.py`. Orbit sizes are in brackets.

| r | K | Stab(K) order | orbits | representatives |
|---|---|---|---|---|
| 00 | ∅ | 5040 | 1 | (0,1) [42] |
| 01 | P₂ | 240 | 3 | (0,2) [10], (2,0) [10], (2,3) [20] |
| 02 | P₃ | 48 | 6 | (0,2) [2], (0,3) [8], (1,3) [4], (3,0) [8], (3,1) [4], (3,4) [12] |
| 03 | 2P₂ | 48 | 4 | (0,2) [8], (0,4) [12], (4,0) [12], (4,5) [6] |
| 04 | C₃ | 144 | 3 | (0,3) [12], (3,0) [12], (3,4) [12] |
| 05 | P₄ | 12 | 8 | (0,2) [2], (0,3) [2], (0,4) [6], (1,3) [2], (1,4) [6], (4,0) [6], (4,1) [6], (4,5) [6] |
| 06 | P₂+P₃ | 8 | 12 | (0,2) [2], (0,3) [4], (0,5) [4], (1,3) [2], (1,5) [2], (3,0) [4], (3,1) [2], (3,5) [4], (5,0) [4], (5,1) [2], (5,3) [4], (5,6) [2] |
| 07 | 3P₂ | 48 | 3 | (0,2) [24], (0,6) [6], (6,0) [6] |

That makes 40 orbits, so B1 would have 40 instances if every type reached it. The first version says two independent methods computed these lists, a permutation action and a VF2 graph-isomorphism test. Neither script is in `scripts/z2_ta_split/` or in the scratch directory, so that claim has no record. On 2026-11-05 a brute-force check over all of S₇ found the stabilizer of each K and the orbit of every ordered non-K pair. It gave the same orbits and sizes, with each representative in a different orbit.

## 4. B0 runs

### 4.1 r00, on the Mac

`scripts/z2_ta_split/execute_b0.py 0` ran Kissat 4.0.4 (`/opt/homebrew/bin/kissat`) with default options, `--time=3600`, nice 19 and no proof, on 2026-11-05 from 00:44 to 01:44, on the Mac (8 cores, 16 GiB) while prompt 43 was also running there.

| r | wall | CPU | conflicts | decisions | propagations | verdict |
|---|---|---|---|---|---|---|
| 00 | 3,600.07 s | 3,527.72 s | 10,383,336 | 62,804,090 | 18,052,607,999 | `s UNKNOWN`, exit 0 |

The log is `~/conway_scratch/ta_split_20261104/logs/kissat_r00_b0.log`. The prompt asks for nice 10. The run used nice 19 and still had 3,527.72 s of CPU in 3,600 s, so the lower priority cost it little. B0 fails for r00. By prompt §4, SAT is closed for this split on r00 at these numbers, and B1 and T do not run for r00.

### 4.2 r01–r07, on omarchy

These runs are Antonio's decision of 2026-11-05 ("omarchy, 7 at once"). They are not the stage 2 of prompt §6. Directory: `~/conway_kit/ta_split_b0_20261105` (`provenance.txt`, `run_b0.sh`, `status.log`, `logs/`, and `cnf_sha256.txt`, whose hashes equal the Mac files). Kissat 4.0.4 (`~/conway_kit/tools/kissat/build/kissat`) ran with default options, `--time=3600`, nice 10 and no proof. All 7 started at 02:32:39. The 9 solvers of `z2_sparse_eval_20261102` ran at the same time, so 16 solver processes shared the 16 hardware threads of omarchy (i9-9900KF, 8 cores, 31 GiB).

All 7 ended at 03:32:39 with `s UNKNOWN` and exit code 0. Copies of the logs and run records are in `~/conway_scratch/ta_split_20261104/omarchy_b0/`.

| r | K | wall | CPU | conflicts | decisions | propagations | verdict |
|---|---|---|---|---|---|---|---|
| 01 | P₂ | 3,600 s | 3,575.25 s | 1,065,630 | 7,257,224 | 3,399,781,604 | `s UNKNOWN` |
| 02 | P₃ | 3,600 s | 3,548.79 s | 1,071,012 | 6,604,755 | 3,178,440,868 | `s UNKNOWN` |
| 03 | 2P₂ | 3,600 s | 3,575.27 s | 1,026,895 | 6,306,900 | 3,236,281,982 | `s UNKNOWN` |
| 04 | C₃ | 3,600 s | 3,558.70 s | 1,432,990 | 6,683,040 | 3,097,260,405 | `s UNKNOWN` |
| 05 | P₄ | 3,600 s | 3,563.86 s | 1,329,855 | 6,690,873 | 3,173,134,398 | `s UNKNOWN` |
| 06 | P₂+P₃ | 3,600 s | 3,572.62 s | 1,209,003 | 5,805,723 | 3,025,672,636 | `s UNKNOWN` |
| 07 | 3P₂ | 3,600 s | 3,575.33 s | 1,013,872 | 5,417,965 | 3,072,337,789 | `s UNKNOWN` |

These runs searched far less than the r00 run. Each had close to a full hardware thread (3,549–3,575 s of CPU), but it made 1.01M–1.43M conflicts and 3.0–3.4 billion propagations, against 10.38M conflicts and 18.1 billion propagations for r00 on the Mac. With 16 solvers on 8 cores, each run had half a physical core and shared caches and memory bandwidth with 15 others. For scale, note 31's 21 refuted dense types needed 24,095 (r14) to 3,226,693 (r10) conflicts, with CaDiCaL on the v1 CNFs, so the comparison is rough. The runs meet the letter of the decision rule, but for r01–r07 they are weaker evidence than the r00 run. The rule forbids extending a limit to rescue a probe. Whether a repeat on an unloaded machine counts as that is Antonio's call.

### 4.3 Verdict

B0 fails for all 8 types. By prompt §4, SAT is closed for this split on r00–r07 at the numbers above. B1 and T do not run, and no DRAT rerun was due. Prompt §5 (the Lean design) is written only after a pass, so this note has none.

## 5. Probe T counts

T was not due for any type. The first version gave the counts 1,044 (r00), 6,564, 14,544, 13,466, 2,910, 24,368, 37,632 and 6,456 (r07), and it declared the stop rule triggered for r02, r03, r05 and r06. Those numbers are the L-set classes of note 29 §3.4, the orbits of L ⊆ (bases − K) under Stab(K). They ignore orientation. Probe T counts something else: the Stab(K)-classes of assignments of the free `oL` bits that satisfy the orientation cuts of `cutV2`.

On a non-K base at most one bit is true (§3.3), so a free assignment is an orientation of some of the non-K bases. Without the cuts, Burnside's lemma over Stab(K) gives these class counts:

| r | 00 | 01 | 02 | 03 | 04 | 05 | 06 | 07 |
|---|---|---|---|---|---|---|---|---|
| classes | 2,142,288 | 14,804,964 | 24,525,180 | 24,529,320 | 2,821,602 | 32,425,569 | 48,905,694 | 8,178,534 |

For r00 this is the number of oriented graphs on 7 vertices (OEIS A001174). These are upper bounds. The counts leave out `g1Clauses` and `g3Clauses`, so the count the stop rule needs is not known.

## 6. Stage 2

The first version had an omarchy plan here, and it is removed. It described the wrong machine (32 cores and 64 GiB; omarchy has an i9-9900KF with 8 cores, 16 threads and 31 GiB), used the 92.7 GiB free figure of 2026-11-04 and DRAT growth rates that nobody had measured, and its trigger was never reached. Prompt §6 asks for a plan only when the full split needs more than the Mac can do in 24 h. The runs of §4.2 are a separate decision by Antonio.

## 7. States (AGENTS §2)

| Item | State |
|---|---|
| `noInvolution_of_ktype_cnfs_v2` (`Conway/Z2KTypeV2.lean:74`) | PROVED (choice-free), axioms [propext, Quot.sound], as recorded in its docstring and `#print axioms` line; not rebuilt here. An implication: hZ2 follows from refutations of `cnfZ2K2 r` for r = 1..28 and of the 12 Z2KE subcases. |
| `oL` variable map, point-swap check | EXPLORED: `#eval` output, checked against the exported unit files and the base CNF |
| B0 instances | EXPLORED: built in Python, checked byte for byte against `MANIFEST.tsv` |
| Stab(K) orbit lists | EXPLORED: Python constants, rechecked by brute force |
| Zero-conflict screen, r00–r07 | EXPLORED |
| B0, r00 | EXPLORED (`s UNKNOWN` at 1 h) |
| B0, r01–r07 | EXPLORED (`s UNKNOWN` at 1 h, on a loaded machine) |
| `scripts/z2_ta_split/*.py` | EXPLORED: one-off tools, not covered by `tests/test_canonical_sat_compilers.py` |
| Star split, `z2_sparse_eval_20261102` | EXPLORED |
| r00–r07, hZ2 | PENDING |

## 8. Corrections to the first version

1. Its §1.1 said B1's condition was "not met" for every type. Only r00 had a B0 result, so for r01–r07 the condition was undetermined.
2. Its §1.2 said the `z2_sparse_eval` solvers had run ">2,700 CPU hours each". The claim is false according to the current state of the repository. They had run about 50 h of wall time, and at 02:38 `ps` showed 47.2 h of CPU time for each CaDiCaL run.
3. Its §2.4 marked local times (CET) as UTC. `2026-11-05T00:40:58Z` and `01:45:16Z` are 00:40:58 and 01:45:16 CET. The uptimes recorded with them (2 days 53 min, 2 days 1 h 57 min) put the boot at about 23:48 CET on 2026-11-02, and `uptime` at 02:30 on 2026-11-05 agrees.
4. Its §4 gave 1,489,120,441 propagations for r00. The claim is false according to the current state of the repository: the log says 18,052,607,999. It also left out the CPU time (3,527.72 s) and the nice level (19, where the prompt says 10). `b0_run_results.json` has `process_time_sec: 0.0` because the regex in `execute_b0.py` does not match Kissat's `58m 48s  3527.72 seconds` line.
5. Its §5 said two independent methods computed the orbit lists. No script for either method is on disk. The lists themselves are right (§3.5).
6. Its §5.2 gave note 29's L-set classes as Probe T counts and declared the stop rule triggered. T was not due, and those numbers count a different object (§5).
7. Its §6, the stage-2 plan, is removed (§6).
8. Its §7 labelled the Python tools, the checksums and the orbit lists COMPILED, and its conclusion called the checks "certified". They are EXPLORED (§7). For Python, COMPILED covers only production compilers that pass `tests/test_canonical_sat_compilers.py`.
9. It left out the point-swap check (§3.2), how the r00 instance was built (§3.3), and the B0 runs of r01–r07 (§4.2).

hZ2 is PENDING.
