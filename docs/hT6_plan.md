# hT6 closure plan (written 2026-10-20)

This file is a work plan for agents. It assumes you have read `AGENTS.md`, in particular §2
(four-state taxonomy), §5 (Lean notes) and §7 item 5 (hT6). Every claim below is a snapshot
from 2026-10-20 17:30 CEST. Re-check the state on disk and on omarchy before acting on it.

Current status of hT6 (`GrandClassification.Z3FpfT6CnfUnsat`): **PENDING**. Case (2,0) is
PROVED (choice-free) by `T6P.no_case_2_0` and PROVED at CNF scope (proofs/z3*fpf*t6s/). The
other 11 cases of `casesT6S` are PENDING: (0,0), (1,1), (2,2), (3,1), (3,3), (4,0), (4,2),
(4,4), (5,1), (5,3), (5,5).

Closing all 11 with drat-trim-verified refutations gives hT6 PROVED at CNF scope only (as for
hT27). The automorphism classification also needs hZ2 and hF3, which are PENDING.

## Rules for agents working on this plan

- Follow `AGENTS.md` §2 for every reported result. A solver verdict without a drat-trim

`s VERIFIED` is EXPLORED. A Lean result needs its `#print axioms` line and its axiom set.

- Run every SAT solve and DRAT check on omarchy (SSH over Tailscale; ask the user for the

address if your memory does not have it), never on the Mac. Work in a new dated directory
  under `~/conway_kit/` with `provenance.txt`, `sha256` files and a driver that writes
  `status.log`. Launch with `setsid nohup`.

- When you kill a process over SSH, use a bracket pattern (`pkill -f "[c]adical ..."`), or the

command kills your own SSH session.

- Ask the user before you stop a run, delete a file on omarchy, or change the policy in

`AGENTS.md`. The open decisions are listed in "Decisions that need the user" below.

- Never commit `scripts/omarchy_telegram_monitor.py`. It contains a hard-coded bot token.
- Lean: build one heavy target per `lake build`. Prefer choice-free proofs (see `AGENTS.md` §5

for the tactics that pull in `Classical.choice`).

- When you finish a task, update its row in the status table and add a dated line to the log

at the end of this file. Record negative results too.

## Status table

| Id | Task | Depends on | Status |
| --- | --- | --- | --- |
| P0.1 | Commit the T6N modules and recheck the omarchy hashes | none | done |
| P0.2 | Lean lifting lemmas and `hT6_of_cases` | none | done |
| P0.3 | Fix the certificate check of `t6_long_48h` | none; before 2026-10-22 00:46 | watcher armed; outcome pending |
| P0.4 | Fix the Telegram monitor coverage and the token | none | done |
| P0.5 | Smoke-test CaDiCaL 2.1.3 | none | done |
| E1 | Triage with unproved symmetry breaking on Cov n | P0.5, D1 | running |
| E2 | Timing sample of φ cubes | P0.5, D1 | running |
| P2 | Lean symmetry breaking on Cov n (`cnfT6F`) | E1 positive, P0.2 | blocked |
| P3 | Cube-and-conquer on φ | E2 positive, P0.2 | blocked |
| P4 | Core mining and extra counting clauses | none | open |

## State on 2026-10-20

### Runs on omarchy

| Directory | Content | Started | Planned end | Status |
| --- | --- | --- | --- | --- |
| `t6n_20261020` | T6N (1,1), (2,2), (3,3), (4,4); CaDiCaL 1.9.5 + DRAT; 12 h each; 4 in parallel; nice 15 | 10-20 14:44 | 10-21 02:44 | EXPLORED |
| `t6n_20261020` (queue) | T6N (5,5), (3,1), (4,0), (4,2), (5,1), (5,3) | after the first batch | about 10-22 14:44 if all time out | EXPLORED |
| `t6_long_48h` | T6C (3,1) + DRAT, 48 h | 10-20 00:46 | 10-22 00:46 | EXPLORED |
| `fixed3_w_20261017` | hF3, not hT6: 10 cases in parallel |  |  | EXPLORED |

At 16.5 h, T6C (3,1) had 13.5 M conflicts, 287 526 active variables (33 %) and a 5.95 GB DRAT.

### Earlier attempts per case

| Case | Attempts and results |
| --- | --- |
| (0,0) | T6S 48 h UNKNOWN. T6N(0,0) has the same clause list as T6S(0,0). Not queued anywhere. |
| (1,1), (2,2), (3,3) | T6S 48 h UNKNOWN. T6N now running. |
| (3,1) | T6S crashed (SIGSEGV) at 43.4 h. T6C 6 h UNKNOWN. T6C 48 h now running. |
| (4,0) | T6S 48 h UNKNOWN. T6C 6 h UNKNOWN. |
| (4,2) | T6S 6 h UNKNOWN, then stopped at 7.6 h. T6C crashed (SIGSEGV) at 5.6 h. |
| (4,4) | T6S 6 h UNKNOWN, then stopped at 3 h. T6N now running. |
| (5,1), (5,3) | T6S 6 h UNKNOWN. T6C 6 h UNKNOWN. |
| (5,5) | T6S 6 h UNKNOWN. T6N queued. |

The cnfT6 runs of 2026-10-16 (one per level, 21 h) were stopped by a reboot. The cnfT6L runs
of 2026-10-17 were stopped after 26 min. The older Python-encoder profile campaign
(`t6_probe_20261016`: 12 of 14 probe cubes UNSAT, no Lean bridge, no valid certificate) is
weak evidence that splitting the neighbourhood of orbit 0 helps.

### Known problems

1. CaDiCaL 1.9.5 died with SIGSEGV on T6S(3,1) (43.4 h, 904 MB resident) and on T6C(4,2)

(5.6 h, 646 MB). Neither was out of memory. The drivers log a crash as
   `rc=139 s UNKNOWN`, so read the rc. CaDiCaL 2.1.3 is at
   `~/conway_kit/tools/cadical2/build/cadical`.

2. `t6_long_48h/run_long.sh` calls drat-trim without `-t`. The default limit is 40000 s

(`drat-trim.c:29`), after which drat-trim prints `s TIMEOUT`. The script does not write
   the check verdict to `status.log`, and the directory has no `provenance.txt`. The DRAT
   grows about 0.36 GB/h, so expect about 17 GB at 48 h. drat-trim keeps the proof in RAM.
   Nobody has measured whether that fits in 32 GB beside the other solvers.

3. The T6N CNFs were exported from uncommitted files (`Conway/Z3FpfT6NRow.lean`,

`Z3T6NCnf.lean`) on branch `feat/ht6-closure`.

4. `Z3FpfT6CnfUnsat` makes a level use one CNF family for all its b. A certified T6C(3,1)

and a certified T6N(3,3) therefore do not close level 3 as written. P0.2 fixes this.

5. The Telegram monitor on omarchy watches `fixed3_w_20261017` and the finished

`t6c_triage_20261019`. It does not watch `t6n_20261020` or `t6_long_48h`.

6. Disk: 167 GB free, total DRAT growth about 4 GB/h (estimated from file sizes), so about

40 h of headroom. About 40 GB of it is DRAT from fixed3_w runs that ended `s UNKNOWN`.

### Working hypothesis (not proved)

Row 0, `Gauge` and the σ normal form (`T6S.sigma_normal`) fix the 13 orbits {0} ∪ P. The 20
orbits of Cov n = W ∪ F = [n+1, 5] ∪ [18-n, 32] are not ordered, and they have no gauge
(`Gauge` only constrains orbits adjacent to orbit 0, and row 0 is zero on Cov n). Each partial
assignment therefore has (5-n)! · (15+n)! · 3^20 relabelled copies, about 4.5 · 10^25 for
n = 3. CDCL cannot use this symmetry.

Evidence against the hypothesis being sufficient: the W sort for hF3 (`fixed3_w`) gave no
verdict in 12 h on 13 cases.

The shift-1 permutation φ is also still free. From `T6L.lemB1`, `Tri6` and
`CnfT6N.offUnits`, φ is the identity on the T-block and a derangement of the 12 - n N-orbits.
This is a hand derivation and not a Lean lemma. The raw derangement counts are 1854 (n = 5),
14 833 (n = 4), 133 496 (n = 3), 1 334 961 (n = 2), 14 684 570 (n = 1) and 176 214 841
(n = 0).

Case (2,0) died in 37 s with a core local to orbits 0, 1, 2. The other cases survived 6 to
48 h, which suggests no comparable local obstruction (observation, not proof).

## Phase 0: housekeeping

### P0.1 Commit the T6N modules

- Commit `Conway/Z3FpfT6NRow.lean`, `Z3T6NCnf.lean`, and the matching changes in

`lakefile.toml`, `Conway.lean`, `Conway/GrandClassification.lean`, `docs/hT6_structure.md`
  and `AGENTS.md`. Do not commit the monitor script or unrelated untracked files.

- Re-export with `lake exe z3t6ncnf` into a fresh directory and compare the sha256 of each

file against `~/conway_kit/t6n_20261020/sha256.expected`.

**Done when.** The commit exists, all 10 hashes match, and the commit hash is appended to
`t6n_20261020/provenance.txt` (ask the user before editing files of a running directory).

### P0.2 Lean lifting lemmas and `hT6_of_cases`

- Prove `unsat_append` (if `¬ Satisfiable F` then `¬ Satisfiable (F ++ G)`) from

`evalCNF_append` (`Conway/Z3FpfCNF.lean:189`).

- Prove `cnfT6C` unsat from `cnfT6S` unsat, and `cnfT6N` unsat from `cnfT6C` unsat, for each

(n, b). Both follow from the definitions (`cnfT6C n b = cnfT6S n b ++ coverClauses n b`,
  `cnfT6N n b = cnfT6C n b ++ offUnits n`).

- Prove `hT6_of_cases`: if every (n, b) ∈ `casesT6S` with (n, b) ≠ (2, 0) has

`¬ Satisfiable (cnfT6N n b).2`, then `Z3FpfT6CnfUnsat` (use its fifth disjunct per level).

- Expose it in `Conway/GrandClassification.lean` and update the docstring there and in

`AGENTS.md` §7 item 5.

**Done when.** `lake build Conway.GrandClassification` passes, and `#print axioms` for each
new theorem is a subset of `[propext, Quot.sound]`.

### P0.3 Certificate check of `t6_long_48h`

- Write `t6_long_48h/provenance.txt`. Check the CNF sha256 against the T6C(3,1) entry of

`t6c_triage_20261019/sha256.txt`.

- Prepare a check script. If the run ends `s UNSATISFIABLE`, run

`drat-trim T6C_n3_b1.cnf T6C_n3_b1.drat -t 345600 -c T6C_n3_b1.core.cnf` under
  `/usr/bin/time -v`. Log `CHECKED ... <verdict>` to `status.log`, and record peak memory.

- If it ends UNKNOWN or crashes, record that and ask the user before deleting the DRAT.
- If drat-trim runs out of memory, stop and ask the user (decision D3).

**Done when.** The run's outcome and, if UNSAT, the drat-trim verdict are in `status.log`.

### P0.4 Monitor coverage and token

- Add `t6n_20261020` and `t6_long_48h` to the monitor's watched directories.
- Move the token to an environment variable or to a file outside the repo, and add

`scripts/omarchy_telegram_monitor.py` to `.gitignore`. Restarting the monitor on omarchy
  needs the user's approval.

**Done when.** The monitor reports on both directories, and `git check-ignore` lists the
script.

### P0.5 Smoke test of CaDiCaL 2.1.3

Run `tools/cadical2/build/cadical` with DRAT on `t6s_lean_20261017/T6S_n2_b0.cnf` and check
the proof with drat-trim.

**Done when.** The run ends `s UNSATISFIABLE` and drat-trim prints `s VERIFIED`. From then on,
use 2.1.3 for every new run longer than 6 h.

## Phase 1: decision experiments (everything here is EXPLORED)

### E1 Unproved symmetry breaking on Cov n

Write `scripts/t6_cov_sbp.py`. It reads `cnfT6N n b` and appends two groups of clauses.

1. Gauge rule. Order P = [1, n] ∪ [6, 17-n] by index. For each j ∈ Cov n, each p ∈ P and each

s ∈ {1, 2}, add the clause ¬S p j s ∨ S p j 0 ∨ OR over p' ∈ P with p' < p and s' ∈ {0, 1, 2}
   of S p' j s'. It says that the first P-orbit with an edge to j has an edge at shift 0. It
   needs no auxiliary variables.

2. Order rule. Inside W and inside F, consecutive orbits j < j' have lexicographically

non-decreasing P-profiles. The profile of j is the 36 bits S p j s (p ∈ P in index order,
   s = 0, 1, 2). `T6L.lemC` gives each profile exactly two ones per shift. Use any correct
   lex encoding. Aux-free pattern clauses as in `wClauses` (`Conway/Z3Fixed3WSort.lean`)
   make P2 easier.

Variable numbering. Replicate `litOf`, `xvar` and `dvar` from the Lean source
(`Conway/Z3FpfCNFT27.lean:75`). Check the script by confirming that the literal it computes
for S 0 j 0, j ∈ P, occurs as a positive unit clause in the exported CNF, and that S 0 j s for
j ∈ Cov n occurs as a negative unit.

Paper soundness argument (to be formalized in P2). First choose for each Cov orbit one gauge
shift that satisfies rule 1. This depends only on that orbit's own P-profile, and P is fixed.
Then sort W and F by the gauged profiles. Both steps preserve `SysT6 n`, the σ units (on
P × P), `coverClauses` (each clause is an OR over all three shifts of one Cov orbit) and
`offUnits` (T-N and T-T only).

Runs. Use cases (0,0), (3,1), (3,3), (4,4) and (5,5), without proofs, 6 h each, with CaDiCaL
2.1.3 and with Kissat 4.0.4 (Kissat has not been run on any T6 instance). Use the cores the
user assigns (D1).

A satisfying assignment proves nothing until it is decoded and checked as a 99 × 99 adjacency
matrix with the srg(99,14,1,2) equations. Report it to the user at once and make no other
claim.

**Positive result.** At least one case that survived 48 h ends `s UNSATISFIABLE` within 6 h.
Then start P2.

### E2 Timing sample of φ cubes

For (5,5) and (4,4), draw 30 random derangements φ of the N-block, uniformly. Append as units
S φ⁻¹(j) j 1 for each N-orbit j (per `lemB1`, exactly one k ∈ P has S k j 1). Run each cube
for 1 h without proofs, once on plain `cnfT6N` and once with the E1 clauses.

Report the median and the maximum time, and how many cubes the solver refutes at once by
propagation. For scale, without symmetry reduction the n = 4 cases need about 44 500 cubes and
the n = 5 cases about 5 600. At 1 min per cube, n = 4 takes about 2 days on 16 cores; at
10 min, about 19 days.

**Positive result.** The median cube takes a few minutes or less. Then start P3 for n = 4
and n = 5.

### If both experiments are negative

Symmetry is then probably not the main obstacle. Record the result here, keep P4 going, and
ask the user how to proceed. Options include a pseudo-Boolean route (roundingsat and VeriPB
are installed on omarchy), but that changes the PROVED rule (D3).

## Phase 2: Lean symmetry breaking on Cov n (after a positive E1)

- Templates are `Conway/Z3Fixed3WSort.lean` (`exists_rep_sorted`, `wClauses`, `rowBlock`),

`perm` and `shift` in `Conway/Z3FpfRelabel.lean`, and `T6S.sysT6_perm`
  (`Conway/Z3FpfT6Sigma.lean`, block-preserving permutations).

- Prove `exists_cov_normal`. Every solution of `cnfT6N n b`'s system can be changed by

permutations inside W and inside F and by a shift on each Cov orbit into one that satisfies
  both rules, keeping `SysT6 n`, the σ normal form, `coverClauses` and `offUnits`.

- Define `cnfT6F n b = cnfT6N n b ++ gaugeClauses n ++ orderClauses n b`. Prove `cnfT6F_sound`

and the bridge to `hT6_of_cases` (via the lifting of P0.2, or as a new family). Add an
  exporter `lake exe z3t6fcnf`.

- Run DRAT on omarchy with CaDiCaL 2.1.3, drat-trim `-t` of at least 4 times the solve time.

**Done when.** The Lean side builds with axioms in `[propext, Quot.sound]`, and each case
has a verified certificate or a recorded UNKNOWN.

## Phase 3: cube-and-conquer on φ (after a positive E2)

- Use `ConwayCNF.unsat_of_cubes` (`Conway/CnfCube.lean`) and the style of

`scripts/cubes_to_lean.py`.

- n = 4 and n = 5. A decision tree over the variables S k j 1 (k, j in the N-block) covers

every assignment without any classification theorem. Leaves that are not derangements die
  by unit propagation, but each leaf still needs a drat-trim `s VERIFIED` certificate.

- n ≤ 3. The raw counts are too large. Add Lean-proved lex-leader clauses for generators of

the stabilizer of `cp n b` (swap two N-N pairs, swap inside an N-N pair, permute T-N pairs
  together with their T partners), or a kernel-checked classification in the style of
  `Z3Fixed3Sym`. `AGENTS.md` records 12 550 (σ, φ) classes for n ≤ 5.

## Phase 4: in parallel

- For every UNSAT case, extract the core (`drat-trim -c`) and look for a hand proof, as the

(2,0) core led to `T6P.no_case_2_0`. Write findings in `docs/hT6_structure.md`.

- `T6Links.tn_link` (= 2) and `T6Links.tt_disjoint_link` (= 5) are PROVED but are in no CNF.

They are quadratic, so an encoding needs product literals and `eqEncode`. Expect little:
  the cover clauses, derived the same way, gave no verdict in 6 h.

## Decisions that need the user

| Id | Question | Answer |
| --- | --- | --- |
| D1 | Which cores go to E1 and E2: pause the T6N queue after its first batch (2026-10-21 02:44), take cores from fixed3_w, or both? | both |
| D2 | May the about 40 GB of DRAT from fixed3_w runs that ended `s UNKNOWN` be deleted? | if it is useless yes |
| D3 | If drat-trim cannot check a large proof in 32 GB, is a CaDiCaL 2.1.3 `--lrat` proof with an LRAT checker acceptable? This changes `AGENTS.md` §2. | yes this would be acceptable |

## Log

- 2026-10-20: plan written from the omarchy state at 17:30 CEST. No task started.
- 2026-10-20 18:40 CEST: P0.1. Commit `10d571200c85c28c60221a6c6643d5ba403250f1` on `feat/ht6-closure` records the T6N modules. The ten CNFs already on omarchy match `t6n_20261020/sha256.expected`. A fresh `lake exe z3t6ncnf` from that commit matches the same ten hashes. The commit hash is appended to `t6n_20261020/provenance.txt`. The T6N solvers were left running. hT6 stays PENDING.
- 2026-10-20 18:49 CEST: P0.2. `lake build Conway.GrandClassification` succeeds. `ConwayCNF.unsat_append`, `CnfT6C.unsat_of_cnfT6S`, `CnfT6N.unsat_of_cnfT6C` and `CnfT6N.unsat_of_cnfT6S` are PROVED (choice-free), axioms [propext]. `Matrix99.hT6_of_cases` is PROVED (choice-free) as an implication, axioms [propext, Quot.sound]. These lemmas are in the working tree, not in `10d5712`. They do not change the exported CNFs. The 11 refutations are PENDING, so hT6 stays PENDING.
- 2026-10-20 18:40 CEST: P0.3, partial. `t6_long_48h/T6C_n3_b1.cnf` sha256 is `436d6c400ad3a51233d6b9bb5fd6dede7a32e88bd9a6b33dcdb1e3d073a2b732`, the same as `t6c_triage_20261019/sha256.txt`. Wrote `provenance.txt` and `check_long.sh` (`drat-trim -t 345600 -c`, `/usr/bin/time -v`, a `CHECKED` line). The solver was still running (about 18 h, DRAT about 6.0 GB). `run_long.sh` was already loaded and still calls drat-trim without `-t` if the solve returns `s UNSATISFIABLE`. `check_long.sh` was not started. No file was deleted.
- 2026-10-20 18:44 CEST: P0.4, partial. Token and chat id moved to `~/conway_kit/.telegram_bot_token` and `.telegram_chat_id` (mode 600). `scripts/omarchy_telegram_monitor.py` no longer contains the token, and `git check-ignore` lists it. `--print` reports `t6n_20261020` (4 solvers, no verdict, 2.79 GB of DRAT) and `t6_long_48h` (1 solver, no verdict, 6.00 GB). It also sees 15 CaDiCaL processes: 10 `fixed3_caseW*` running, 10 finished in that log without `s VERIFIED`, 4 T6N, 1 T6C. The process started earlier (pid 849638) is still the old script. It was not restarted.
- 2026-10-20 18:42 CEST: P0.5. `~/conway_kit/cadical2_smoke_20261020`, CaDiCaL 2.1.3 `--no-binary` on `t6s_lean_20261017/T6S_n2_b0.cnf`, nice 19. `s UNSATISFIABLE` at 18:41:48 (rc=20, CaDiCaL's UNSAT exit), drat-trim `s VERIFIED`, check RSS peak 396284 kB. The text proof has 6600 duplicate-literal warnings; drat-trim deleted those literals and still printed `s VERIFIED`. New runs longer than 6 h use 2.1.3. The (2,0) case was already PROVED at CNF scope with 1.9.5; this run does not replace that certificate.
- 2026-10-20 18:55 CEST: P0.4 restarted. Old monitor stopped. New process pid 1118245, log line `Starting omarchy Telegram monitor`. It watches `t6n_20261020` and `t6_long_48h`. P0.3 handoff: `t6_long_48h/handoff_check.sh` pid 1118263 waits for the solver. If the verdict is `s UNSATISFIABLE`, it stops the drat-trim started by the loaded `run_long.sh` and runs `check_long.sh` (`-t 345600`). Any other verdict leaves the DRAT in place. The CaDiCaL process was still running.
- 2026-10-20 19:23 CEST: E1 queue corrected. The first driver counted the reserved T6N and T6C solvers against its cap of 6 and started only `n0_b0` on CaDiCaL 2.1.3. The cap now counts only `t6_e1_20261020` binaries. Six are running: CaDiCaL and Kissat on (0,0), (3,1) and (3,3). (4,4) and (5,5) stay queued. T6N (4,4) had already exited `rc=139` at 18:52 (`s UNKNOWN`); the queue had started T6N (5,5) before the pause. That second-batch job was stopped. Its DRAT file was kept. The three older T6N jobs were left running.
- 2026-10-20 19:00 CEST: Phase 1 started. D1: the ten `fixed3_w_20261017` solvers were stopped (DRAT files kept; `run_one.sh` replaced so the pool does not relaunch). The T6N second batch will not start (`run_one.sh` replaced; the four running solvers keep `run_one.sh.batch1`). Core split: E1 at most 6 solvers, E2 at most 5. `t6_long_48h` and the four T6N jobs were left running. Both experiments are EXPLORED (no proofs).
- 2026-10-20 19:26 CEST: E2 queue is up. Directory `t6_e2_20261020`, seed `16781261301920544752`, 30 derangements of the N-block for (5,5) and 30 for (4,4), 120 jobs (plain and the E1 clauses). Base CNF hashes match `t6n_20261020`. The clause script matches `scripts/t6_cov_sbp.py` (`8563c507…`). Driver pid 1123771, five CaDiCaL 2.1.3 binaries, no proof file. After about 10 minutes, `results.csv` is still the header only: 0 finished, 0 propagation refutations, no `s SATISFIABLE`. The sample stays EXPLORED. P3 stays blocked.
- 2026-10-21: research note `docs/hT6_discriminant_route.md`. The discriminant argument (Djematene, Zenodo 10.5281/zenodo.23305123; reviewed in research/discriminant_obstruction/) excludes every fixed-point-free order-3 automorphism with no search. Rechecked by hand, no error found. EXPLORED, not formalized. Mathlib import clashes with `Conway/Matrix.lean` on exactly 2 names. No solver run. hT6 stays PENDING.
- 2026-10-21: hT6 superseded on branch `feat/z3fpf-discriminant` (worktree `.worktrees/z3fpf-disc`, not committed). `Matrix99.conway_no_z3_fpf` (ConwayLattice/Bridge.lean) is PROVED (classical), axioms [propext, Classical.choice, Quot.sound]: no fixed-point-free order-3 automorphism, from the discriminant obstruction (`ConwayLattice.no_QMData`). No SAT run. The hT6 SAT tasks (E1, E2, P2, P3) are no longer needed for the classification; whether to stop the running omarchy jobs is for the user to decide.
