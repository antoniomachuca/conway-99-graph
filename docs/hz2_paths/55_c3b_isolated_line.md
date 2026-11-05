# Note 55. C3b at an isolated line, decided by SAT (prompt 43)

**Outcome.** T1 did not decide C3b. The 31 pilot classes timed out at 300 s, and classes 7, 21 and 32 timed out at 3,600 s after 36 to 39 million conflicts each. T1 therefore stopped at gate G2 (prompt 43 §6, the "mostly TIMEOUT" row), and the other 2,817 law-passing classes were not run. The encoder had passed its checks first: 3,894 control lines by two methods and 2,600 equivalence assignments, with no failure. T2 refuted all three LP-feasible closed-star draws of note 51 (seed 9, cases 0 to 2). Kissat returned UNSAT on each, and drat-trim returned `s VERIFIED` with exit code 0. The cores hold 32 to 44 % of the clauses. These refutations are PROVED at CNF scope for those three CNFs only. They refute those draws, not r01. No K-type of r00–r07 is removed, and hZ2 stays PENDING.

Dates 2026-11-04 and 11-05. Worktree `.worktrees/hz2-cubes`, branch `feat/hz2-cube-and-conquer`. The run committed nothing; this note and `scripts/z2_c3b/` were committed on 2026-11-05 after the check of §7. Orca run `run_bbf980f23e83`.
- Coordinator: Claude Opus 5.5.
- Helpers: three Antigravity terminals running Gemini 3.8 Flash (High). H1 and H2 are coders; H3 is the auditor.
- Scripts are in `scripts/z2_c3b/`. Bulk output is in `~/conway_scratch/c3b_20261104/`.
- Specs and helper reports are in `scratch/hz2_p43/helper_specs/` and `scratch/hz2_p43/helper_out/`.
- Solver: Kissat 4.0.4 (`/opt/homebrew/bin/kissat`), started with `nice -n 10`. In the pilot and the long runs the runner itself ran under `caffeinate -i nice -n 19`, so Kissat ran at nice 20, the macOS maximum (§7). Proofs are checked by drat-trim (`~/conway_scratch/tools/drat-trim/drat-trim`, `-t 20000`).
- Machine: Mac (Apple M2, 16 GiB). No Lean was run and nothing ran on omarchy.

## 1. The system

Line e = 0, so p = 0 and p′ = 1. P = {0, …, n−1} with n = 2m − 2 and twin x′ = x xor 1. W is the list of pairs (i, j) with i < j and j ≠ i xor 1, in lexicographic order: 60 pairs at m = 7 and 180 at m = 11. τ twins both points of a pair. The page bit h[x][w] is DIMACS variable 1 + x·|W| + w.

The constraints, each encoded as an exact equality:
- D1: Σ_x h[x][w] = 2.
- D2: Σ_w h[x][w] h[y][w] = 1 − [y = μx], for x < y.
- D3: Σ_{w ∋ z} h[x][w] = R(z, x).
- D4: Σ_w h[x][w] h[z][τw] = N(x, z), for all ordered (x, z).

R and N come from `formulas_perm` (`scripts/z2_isolated_line/phi_search.py`), extended to general n (`formulas_general`). A right-hand side of 0 in D2 or D4 is written as binary clauses. A right-hand side of at least 1 uses product bits, each a full equivalence, and a sequential-counter equality.

Encoder: `c3b_cnf.py`, by H1. Every clause carries a segment label, for example `D3 x=0 z=5`. Class 7 gives 34,172 variables and 121,820 clauses. An m = 11 control star gives 282,060 variables and 1,023,480 clauses.

Status of the inputs: (B) and N2 are **EXPLORED** (note 53 §10). Every conclusion below is conditional on them.

## 2. Encoder checks (gate G1)

### 2.1 Formulas
- `formulas_general` equals `formulas_perm` on 3,132 of 3,132 class records (H1).
- H3 implemented R and N from the text definitions alone, and they agree on all 3,132 classes.
- Every row and column sum of R and N for class 7 is 20 (H3, s3).

### 2.2 Positive controls (H2, `controls.py`)

Every control line with W nonempty was checked: 3,894 lines, with Paley(9) excluded because its W is empty. Method 1 takes Φ, μ and ν from the cache `q0_ctl.pkl`. Method 2 recomputes them from the edge lists in `data/controls/`. Each line was checked two ways: by evaluating every clause in Python under `aux_assignment`, and by Kissat on the CNF plus one unit clause per page bit.

| Family | Lines | Clause failures (M1 / M2) | Kissat SAT (M1 / M2) | Other |
|---|---|---|---|---|
| BvLS | 2,673 | 0 / 0 | 2,673 / 2,673 | 0 |
| Γ₄ | 891 | 0 / 0 | 891 / 891 | 0 |
| Γ₃ | 297 | 0 / 0 | 297 / 297 | 0 |
| Γ′ | 33 | 0 / 0 | 33 / 33 | 0 |

The two methods disagree on 0 lines. Log: `h2_controls/controls.jsonl`.

A third, independent extraction by H3 (`ctl_pages.py`) found that `check_pages.py` accepts 3,894 of 3,894 control instances and rejects 1,000 of 1,000 one-flip mutations.

### 2.3 Equivalence (H3, `equiv_test.py`)

`check_pages.py` was written from the definitions before H1's code was read. For each assignment, Kissat decided the CNF plus page units, and the verdict was compared with the checker's.

| Kind | Assignments | Tested | Agree | Disagree | Undecided |
|---|---|---|---|---|---|
| A | uniform random pages, m = 7 | 300 | 300 | 0 | 0 |
| B | random pages satisfying D1, m = 7 | 300 | 300 | 0 | 0 |
| C | random bijections W → S, m = 7 | 400 | 400 | 0 | 0 |
| D | one-flip mutations of controls, m = 11 | 1,000 | 1,000 | 0 | 0 |
| E | D1-preserving swaps of controls, m = 11 | 500 | 500 | 0 | 0 |
| F | unmutated controls, m = 11 | 100 | 100 | 0 | 0 |

Every assignment in kinds A to E was rejected by both sides, and kind F was SAT on both sides. Log: `h3_audit/equiv.jsonl`.

### 2.4 Negative smoke (H1, class 7, 300 s)
- e1: R[0][0] + 1 makes the degree sum of page 0 odd. UNSAT in 14 s.
  - The DRAT rerun gives drat-trim `s VERIFIED`, exit code 0. No log file of that check was kept, and the proof was deleted. The output survives only as a quotation in H1's report (`scratch/hz2_p43/helper_out/h1_prep.out.md`, lines 30–44). The core file `h1_cnf/c7_e1.core.cnf` (header `p cnf 34181 1074`) is on disk.
  - The core has 1,074 clauses, all matched (`core_map.py`): 660 in the 12 segments `D3 x=0 z=*` and 414 in `D4 x=0 z=0`.
- e2: the D2 target of the non-μ pair (0, 2) raised to 2. Then Σ_{x<y} |H_x ∩ H_y| = 61 ≠ 60, which contradicts D1. Kissat ended with **TIMEOUT** at 300 s.
  - Kissat did not find this global counting contradiction within the limit, which is relevant to §3.

### 2.5 Coordinator reruns
- Γ₄ instance 3140 (record 294, line 5): `check_pages` accepts it, and Kissat returns SAT under the cache pages. With one page edge removed, the checker rejects it and Kissat returns UNSAT.

Gate G1 passed at 2026-11-04 20:25Z.

## 3. Pilot (gate G2)

The pilot covers the 31 law-passing classes among ids 0 to 39. H1 ran them with `caffeinate -i nice -n 19 python3 -I -B scripts/z2_c3b/run_classes.py --pilot --time 300 --jobs 2` (Kissat 4.0.4, no DRAT); the log is `pilot/pilot_pass1.jsonl`. The runner starts Kissat with `nice -n 10`, and macOS caps the sum at 20, so Kissat ran at nice 20. Pass 1 ended with 0 SAT, 0 UNSAT and 31 TIMEOUT.

| Class | Vars | Clauses | sha256 (first 12) | Verdict | Seconds |
|---|---|---|---|---|---|
| 0 | 33,804 | 121,080 | 4fdcbeee6a14 | TIMEOUT (300 s) | 300.0 |
| 1 | 34,292 | 122,080 | 6d518b3a6adf | TIMEOUT (300 s) | 300.0 |
| 3 | 34,536 | 122,580 | 908aede466df | TIMEOUT (300 s) | 300.0 |
| 4 | 33,560 | 120,580 | d3f0d677697e | TIMEOUT (300 s) | 300.0 |
| 5 | 33,808 | 121,060 | 9a058237350c | TIMEOUT (300 s) | 300.0 |
| 7 | 34,172 | 121,820 | 1cc8d7c1c509 | TIMEOUT (300 s) | 300.0 |
| 8 | 34,174 | 121,810 | 4d72b8e20c35 | TIMEOUT (300 s) | 300.0 |
| 9 | 34,050 | 121,570 | ceb8801038eb | TIMEOUT (300 s) | 300.0 |
| 10 | 34,296 | 122,060 | 6cb531259434 | TIMEOUT (300 s) | 300.0 |
| 11 | 33,808 | 121,060 | 3d935736138c | TIMEOUT (300 s) | 300.0 |
| 12 | 34,296 | 122,060 | f030504860f0 | TIMEOUT (300 s) | 300.0 |
| 16 | 34,048 | 121,580 | 6a56cd5fc96d | TIMEOUT (300 s) | 300.0 |
| 17 | 34,296 | 122,060 | 06fcd9cb787a | TIMEOUT (300 s) | 300.0 |
| 19 | 34,416 | 122,320 | 997a0bd27189 | TIMEOUT (300 s) | 300.0 |
| 20 | 34,418 | 122,310 | 53de24fdf4c7 | TIMEOUT (300 s) | 300.0 |
| 21 | 34,294 | 122,070 | 2eebe6f350b1 | TIMEOUT (300 s) | 300.0 |
| 22 | 34,540 | 122,560 | 28a06e681dbe | TIMEOUT (300 s) | 300.0 |
| 23 | 34,296 | 122,060 | bb8ddf419551 | TIMEOUT (300 s) | 300.0 |
| 24 | 34,540 | 122,560 | d501a426394f | TIMEOUT (300 s) | 300.0 |
| 25 | 34,540 | 122,560 | 6e6f3211dffc | TIMEOUT (300 s) | 300.0 |
| 26 | 34,540 | 122,560 | 17c6fa80019a | TIMEOUT (300 s) | 300.0 |
| 27 | 34,540 | 122,560 | ebf59c4ca705 | TIMEOUT (300 s) | 300.0 |
| 28 | 33,316 | 120,080 | 283cbaaf7701 | TIMEOUT (300 s) | 300.0 |
| 29 | 33,564 | 120,560 | 086e6f4a940e | TIMEOUT (300 s) | 300.0 |
| 31 | 34,052 | 121,560 | a4a9d3e7c5ff | TIMEOUT (300 s) | 300.0 |
| 32 | 34,054 | 121,550 | 55d19306a439 | TIMEOUT (300 s) | 300.0 |
| 33 | 33,930 | 121,310 | 7f3d49f3231e | TIMEOUT (300 s) | 300.0 |
| 34 | 33,812 | 121,040 | 99b14f5bca4f | TIMEOUT (300 s) | 300.0 |
| 36 | 33,812 | 121,040 | b87207a9e097 | TIMEOUT (300 s) | 300.0 |
| 37 | 33,932 | 121,300 | 0540f397fdec | TIMEOUT (300 s) | 300.0 |
| 39 | 33,808 | 121,060 | c29129be39eb | TIMEOUT (300 s) | 300.0 |

Before G2 the coordinator reran class 7 alone (CNF sha256 `1cc8d7c1c509`, matching the row above). Kissat stopped with `s UNKNOWN` after 7,408,271 conflicts. This rerun left no solver log. Its only record is `scratch/hz2_p43/coordinator_state.md` line 24, which gives the hash match, `s UNKNOWN` and the conflict count, but no time. An uncommitted draft of this note gave 298.6 s, a figure that appears in no file of the run.

### 3.1 Long runs (G2, "mostly TIMEOUT" row)

Following prompt 43 §6, classes 7, 21 and 32 were rerun at 3,600 s with DRAT output (`run_classes.py --ids 7,21,32 --time 3600 --jobs 1 --drat`, H1). The log is `pilot/long3600.jsonl`.

| Class | Stabilizer order | sha256 (first 12) | Verdict | Wall s | CPU s | Conflicts | Decisions | Restarts |
|---|---|---|---|---|---|---|---|---|
| 7 | 8 | 1cc8d7c1c509 | TIMEOUT (3,600 s) | 3600.0 | 3080.1 | 36,405,161 | 92,131,399 | 855,100 |
| 21 | 2 | 2eebe6f350b1 | TIMEOUT (3,600 s) | 3600.1 | 3362.8 | 38,935,013 | 101,395,264 | 871,176 |
| 32 | 8 | 55d19306a439 | TIMEOUT (3,600 s) | 3600.0 | 3197.4 | 38,185,546 | 99,465,200 | 967,048 |

All three stayed open, so T1 stops here (G2). Kissat's `--time` limit is wall-clock time. In the long runs the runner ran at nice 19 and Kissat at nice 20, and they shared the Mac with drat-trim, so their CPU time was lower. Class 32 waited 24 min (2026-11-05 01:20–01:44 CET) for a free solver slot, which another agent's Kissat run had taken. The coordinator deleted the timed-out proofs (6.1, 6.3 and 6.4 GB), since a TIMEOUT proof certifies nothing.

## 4. T2: the note 51 two-anchor system

The export is `two_anchor_cnf.py` by H2, built from `coupled_two_anchor.py` (closed stars, seed 9). Every coefficient is in {−1, 1}, encoded as exact pseudo-Boolean equalities.

| Case | Original vars | Rows | Steps | CNF vars | CNF clauses | sha256 (first 12) | Self-test | Kissat 1,800 s |
|---|---|---|---|---|---|---|---|---|
| 0 | 17,100 | 1,038 | 17 | 651,291 | 2,825,967 | 8e55e82a62c5 | 1,000/1,000 agree | UNSAT (rc 20), 491.3 s; drat-trim `s VERIFIED`, rc 0, 9,160.7 s; core 1,205,773 clauses |
| 1 | 15,868 | 1,038 | 1 | 600,330 | 2,615,913 | 0429166fd27c | 1,000/1,000 agree | UNSAT (rc 20), 927.6 s; drat-trim `s VERIFIED`, rc 0, 5,653.3 s; core 1,153,883 clauses |
| 2 | 16,352 | 1,038 | 15 | 618,079 | 2,681,133 | ffe125f4a896 | 1,000/1,000 agree | UNSAT (rc 20), 225.6 s; drat-trim `s VERIFIED`, rc 0, 2,963.9 s; core 854,064 clauses |

Seconds are the wall-clock time of the first Kissat run. The DRAT reruns gave the same verdict. Core sizes are drat-trim's count (H2's report counts one more, the `p cnf` header line). The sizes reproduce note 51 Table 3.1. Positive control: the Γ₃ restricted option system (134,490 vars, 533,762 clauses) comes out Kissat SAT. Each UNSAT refutes only that closed-star draw, not r01.

## 5. Theory

The pilot ended in the "mostly TIMEOUT" row of prompt 43 §6. That row calls for two things: the measured cost, and symmetry breaking by the class stabilizer as a proposal. Nothing here decides a class.

### 5.1 Measured cost

- At 300 s, Kissat decided none of the 31 pilot classes. The CNFs have 33,804 to 34,536 variables and about 121,000 to 122,600 clauses.
- The coordinator's rerun of class 7 at 300 s made 7,408,271 conflicts and decided nothing (no solver log, §3).
- At 3,600 s, classes 7, 21 and 32 stayed open after 36.4 M, 38.9 M and 38.2 M conflicts. A 12-fold longer limit decided none of them.
- The e2 smoke test of §2.4 is a hand-UNSAT instance whose contradiction is a single global count: D1 forces Σ_{x<y} |H_x ∩ H_y| = |W| = 60, and the raised D2 target makes the same sum 61. Kissat did not refute it in 300 s. The e1 contradiction is local to one page (an odd degree sum), and Kissat refuted it in 14 s with a 1,074-clause core.
- On this encoding, CDCL refutes local parity quickly and does not find a global double count. If C3b is UNSAT at κ_e = 0 for a counting reason, this measurement says CDCL with this encoding is a poor tool for finding it. This reading rests on one smoke instance, so it is **EXPLORED**.

### 5.2 Class stabilizers

Each class is an orbit of the edge-0 stabilizer, of order 46,080 = 2⁶ · 6!, acting on stars at line 0. The stabilizer of a class record permutes P. If it also preserves μ, ν, R and N, which this run did not check, it maps solutions of D1–D4 to solutions. The orders over the 31 pilot classes:

| Stabilizer order | 2 | 4 | 8 | 12 | 16 | 32 | 64 | 128 | 384 |
|---|---|---|---|---|---|---|---|---|---|
| Classes | 6 | 3 | 6 | 1 | 6 | 3 | 1 | 4 | 1 |

Classes 7, 21 and 32 have orders 8, 2 and 8.

### 5.3 Proposal: symmetry breaking by the stabilizer (not run)

- For each generator g of Stab(class), add lex-leader clauses on the page matrix h[x][w], with rows and columns permuted by the action of g on P and on W. This is the standard construction of Crawford, Ginsberg, Luks and Roy (1996), restricted to a set of generators.
- Each generator needs a soundness check: g must map every clause of D1–D4 to a clause of the same CNF. A script can check this before any solver run, by applying g to the clause list and comparing the two sets.
- The gain is at most a factor |Stab| in the number of symmetric search regions, so from 2 to 384, and 8, 2 and 8 for the three long-run classes. Against a 12-fold increase in time limit (300 s to 3,600 s) that decided none of them, a factor of at most 8 is unlikely to be enough on its own. No measurement supports a larger gain.
- A larger symmetry group of the CNF itself, beyond the class stabilizer, has not been measured. A graph-automorphism tool on the clause graph (for example `bliss` or `saucy`) would measure it.
- This is a proposal only, **PENDING**.

### 5.4 T2: what the three refutations mean

- Each CNF encodes the note 51 two-anchor system for one closed-star draw (seed 9, cases 0–2), the three draws that were LP-feasible in note 51. Kissat refuted all three, in 491 s, 928 s and 226 s of wall-clock time. Each refutation was rerun with DRAT output and checked by drat-trim: `s VERIFIED` with exit code 0 for all three (`t2/t2_decisions.json`).
- A refutation of case i says that this draw admits no integer solution. It says nothing about the other closed stars at the two anchors, so it does not refute r01 or any other K-type. Prompt 43 §1 states this limit in advance.
- Note 51 ran HiGHS branch-and-cut with a 10 s limit only, so these refutations do not show that CDCL beats MILP here; no longer MILP run was made.
- The cores are not local. They hold 43 % (case 0) and 44 % (case 1) of the input clauses and 32 % (case 2). A hand proof read off a core this large is not in sight. A mapping of the core clauses back to the rows of the two-anchor system (`case*.map.json`) was not run; it would show whether a small family of rows carries the contradiction. Proposal only, **PENDING**.
- Since the LP relaxation was feasible on all three draws and the integer system is infeasible on all three, the LP is a weak filter for this system. Any future screen of closed-star draws needs the integer system, not the LP.

## 6. Status

| Item | State | Evidence |
|---|---|---|
| Encoder `c3b_cnf.py` (D1–D4) | EXPLORED: Python, tested, no Lean bridge | §2: 3,894 controls by two methods with 0 failures; 2,600 equivalence assignments with 0 disagreements; logs `h2_controls/controls.jsonl`, `h3_audit/equiv.jsonl` |
| e1 smoke CNF (`h1_cnf/c7_e1.cnf`) | PROVED at CNF scope, that CNF only. The drat-trim result is recorded only in H1's report (§2.4) | Kissat `s UNSATISFIABLE` in 14 s (`h1_cnf/c7_e1.kissat.log`); drat-trim `s VERIFIED`, rc 0, quoted in `scratch/hz2_p43/helper_out/h1_prep.out.md`; core file of 1,074 clauses on disk |
| e2 smoke CNF (`h1_cnf/c7_e2.cnf`) | EXPLORED | Kissat TIMEOUT at 300 s; UNSAT by hand (§2.4) |
| Pilot, 31 classes at 300 s | EXPLORED | 31 TIMEOUT; `pilot/pilot_pass1.jsonl` |
| Classes 7, 21, 32 at 3,600 s | EXPLORED | 3 TIMEOUT; `pilot/long3600.jsonl`, `pilot/long_{7,21,32}.kissat.log` |
| C3b at κ_e = 0 (2,848 law-passing classes) | PENDING | T1 stopped by G2 (prompt 43 §6, "mostly TIMEOUT"); 2,817 classes never run |
| Symmetry breaking by the class stabilizer | PENDING | proposal only (§5.3); gain at most \|Stab\| ≤ 384 |
| T2 case 0 CNF (sha256 `8e55e82a62c5`) | PROVED at CNF scope, that CNF only (no Lean bridge) | Kissat `s UNSATISFIABLE`, 491.3 s wall, 1,571,715 conflicts; drat-trim `s VERIFIED`, rc 0, 9,160.7 s; core 1,205,773 of 2,825,967 clauses |
| T2 case 1 CNF (sha256 `0429166fd27c`) | PROVED at CNF scope, that CNF only (no Lean bridge) | Kissat `s UNSATISFIABLE`, 927.6 s wall, 1,860,159 conflicts; drat-trim `s VERIFIED`, rc 0, 5,653.3 s; core 1,153,883 of 2,615,913 clauses |
| T2 case 2 CNF (sha256 `ffe125f4a896`) | PROVED at CNF scope, that CNF only (no Lean bridge) | Kissat `s UNSATISFIABLE`, 225.6 s wall, 623,071 conflicts; drat-trim `s VERIFIED`, rc 0, 2,963.9 s; core 854,064 of 2,681,133 clauses |
| r01 and the other K-types r00–r07 | PENDING | the T2 refutations cover three closed-star draws only (§5.4) |
| IL (no isolated line) | PENDING | any conclusion here is EXPLORED at most: (B), N2 and N0–N4 are EXPLORED (note 53 §10) |
| hZ2 | PENDING | nothing in this note removes a K-type |

Tools and limits: Kissat 4.0.4 (`/opt/homebrew/bin/kissat`), `--time` in wall-clock seconds, started with `nice -n 10` (in the pilot and the long runs under a runner at nice 19 under `caffeinate`, so at nice 20); drat-trim at `~/conway_scratch/tools/drat-trim/drat-trim`, `-t 20000`, with `-c` for the cores. Scripts: `scripts/z2_c3b/` (`c3b_cnf.py`, `run_classes.py`, `controls.py`, `check_pages.py`, `ctl_pages.py`, `equiv_test.py`, `core_map.py`, `kappa_stars.py`, `two_anchor_cnf.py`, `t2_check.py`). Data: `~/conway_scratch/c3b_20261104/` (`pilot/`, `t2/`, `h1_cnf/`, `h2_controls/`, `h3_audit/`). T2 cores: `t2/case{0,1,2}.core`. Proofs were deleted after `s VERIFIED` (UNSAT) or at TIMEOUT, as agreed with Antonio.

## 7. Check after the run

Claude Code checked this note against the files on 2026-11-05 at 11:35. The check was read-only and ran no solver. Script and output: `~/conway_scratch/c3b_check_20261105/` (`verify_p43.py`, `output_20261105T113450.txt`).

Recomputed from the files, and found as this note states:
- `kempty_classes.json` holds 3,132 class records. 2,848 pass the law, 31 of them among ids 0–39, so 2,817 were not run. The stabilizer orders of the 31 are those of §5.2, with 8, 2 and 8 for classes 7, 21 and 32.
- The 31 pilot records are TIMEOUT at 300 s, with `--time=300`. Each CNF's header and sha256 equal its record and its §3 row.
- The three long-run Kissat logs end with `s UNKNOWN`. Their CPU times, conflicts, decisions and restarts, and the wall times in `long3600.jsonl`, equal the §3.1 rows.
- T2: each CNF has the sha256 of `t2_decisions.json`. The first run and the DRAT rerun of each case end with `s UNSATISFIABLE` and exit code 20. Each drat-trim log ends with `s VERIFIED`, and `t2_decisions.json` records exit code 0. The core counts and verification times equal §4 and §6, and the conflict counts equal §6. Each core file has one line more than its clause count, the `p cnf` header.
- e1: Kissat `s UNSATISFIABLE`, exit code 20, 13.95 s. e2: `s UNKNOWN`.
- Controls: 7,788 records, one per line and method, with 0 violated clauses, all Kissat SAT, and equal digests for the two methods on all 3,894 lines.
- Equivalence: 2,600 records with 0 disagreements. Kinds A–E are UNSAT on both sides and kind F is SAT on both sides.
- `/Volumes/Untitled/conway_c3b_20261104/drat/` and `t2/` hold no proof files, as the last paragraph of §6 says.

Three statements of the first version did not match the files. They are corrected above:
1. It said the pilot ran at nice 10. H1's report (`scratch/hz2_p43/helper_out/h1_pilot.out.md`, line 33) shows the runner under `caffeinate -i nice -n 19`, and all 31 pilot records show Kissat started with `nice -n 10`. macOS caps the sum at 20: `nice -n 19 nice -n 10` gives nice 20 on this Mac. The long runs had the same setup.
2. It gave a time for the coordinator's class-7 rerun, which left no solver log (§3).
3. It did not say that the drat-trim check of e1 left no log file (§2.4).

None of the three changes a verdict.
