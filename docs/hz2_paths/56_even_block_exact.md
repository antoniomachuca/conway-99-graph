# Note 56. The even-block law at one anchor: Gate 0 (prompt 44)

**Outcome.** No method passed Gate 0, so no (5,1) class was run (prompt 44 §5.4, stop rule §7.1). Three methods were gated: Kissat 4.0.4 on a flat option CNF (M1-flat), Kissat 4.0.4 on an orbit-value option CNF (M1-ov) and CP-SAT 9.15 with 6 workers (M2). All three refuted the sanity instance N2 at once. All three failed N1, the option form of the P′ K-degree-3 system (k3_00), which is LP-feasible and refuted by a 51-row parity count: each ended without a verdict at 1,800 s. Both Kissat encodings refuted N3 (T2 case 0) with drat-trim `s VERIFIED` and exit code 0. The orbit-value encoding needed 11.6 s for this, against 715.9 s for the flat one. No method found the known point of P1, the Γ₃ restricted system, in 1,800 s, so all three also fail the search half of the gate. Both encoders passed their self-tests with 0 disagreements. No (5,1) class is decided, the even-block law stays PENDING, no K-type of r00–r07 is removed, and hZ2 stays PENDING.

Date 2026-11-05. Worktree `.worktrees/hz2-cubes`, branch `feat/hz2-cube-and-conquer`, nothing committed.
- Coordinator: Claude Opus 5.5. Grill-me round 1 (prompt 44 §3) closed at 11:46 with every recommendation accepted, plus Q8: Antonio allowed Claude sub-agents (Sonnet) for mechanical work, which departs from prompt 44 §8. One Sonnet sub-agent wrote `t2_core_rows.py` (§2), and the coordinator rechecked its totals against its JSON.
- No Antigravity helper was started, because Gate 0 failed (§6 was not reached).
- Machine: Mac (Apple M2, 8 cores, 16 GiB). Nothing ran on omarchy, no Lean was run.
- Scripts: `scripts/z2_eb_exact/`. Bulk output: `~/conway_scratch/eb_exact_p44/` (`opb/`, `cnf/`, `selftest/`, `gate0/`, `t2core/`). Proofs: `/Volumes/Untitled/conway_eb_exact_p44/`, deleted under the rules of `scratch/hz2_p44/shared_rules.md`.

## 1. Precondition (prompt 44 §2)

- `grep -c '<!--' docs/hz2_paths/55_c3b_isolated_line.md` printed 0, and note 55 §6 has its status table.
- `pgrep -fl 'kissat|cadical|drat-trim'` printed nothing.
- T2 case 0 (note 55 §4, §6): Kissat `s UNSATISFIABLE`; drat-trim `s VERIFIED`, exit code 0, 9,160.7 s; core `~/conway_scratch/c3b_20261104/t2/case0.core`, 1,205,773 of 2,825,967 clauses.

## 2. The T2 core by rows (Q2)

`t2_core_rows.py` re-encodes the 1,038 rows of `rebuild_closed_star_case(0, seed=9)` with `HybridPBEncoder`, row by row. The re-encoded CNF has the sha256 of `case0.cnf` (`8e55e82a62c5…`), so the clause ranges are accepted. All 1,205,773 core clauses were matched to rows; 1,370 of them occur in more than one row. A row is counted as in the core if at least one of its clauses is.

| Family | Rows | In core | Core clauses | Clauses |
|---|---|---|---|---|
| a0.orbit / a1.orbit | 30 / 30 | 30 / 30 | 27,928 / 28,615 | 34,802 / 33,538 |
| a0.A / a1.A | 60 / 60 | 60 / 60 | 45,198 / 52,968 | 69,604 / 67,076 |
| a0.B / a1.B | 120 / 120 | 120 / 120 | 230,679 / 289,860 | 515,840 / 491,284 |
| a0.Bov / a1.Bov | 12 / 12 | 4 / 5 | 180 / 741 | 2,992 / 3,156 |
| a0.Btw / a1.Btw | 12 / 12 | 2 / 5 | 6 / 242 | 1,738 / 2,192 |
| a0.C4 / a1.C4 | 144 / 144 | 125 / 135 | 147,868 / 191,865 | 473,564 / 453,884 |
| a0.G3 / a1.G3 | 1 / 1 | 1 / 1 | 1,420 / 1,987 | 63,083 / 58,218 |
| x01 | 80 | 80 | 25,377 | 113,984 |
| cross_symm_A / _B | 100 / 100 | 84 / 81 | 78,674 / 83,653 | 215,893 / 225,119 |

943 of the 1,038 rows are in the core. Both anchors, all 80 `x01` rows and 165 of the 200 `cross_symm` rows take part. The orbit-value refutation of the same rows (§4, ovN3) has a core of 204,126 of 484,857 clauses, and `core_rows.py` maps it to 856 rows. Every orbit, A and B row is in it, along with 194 of 288 C4, 67 of 80 x01 and 164 of 200 cross_symm (`gate0/ovN3_core_rows.json`). Neither core is confined to a small family of rows, so no lemma was read off. Data: `t2core/case0_core_rows.json`.

## 3. Encoders and self-test (prompt 44 §5.1)

- `opb_cnf.py` (flat). −1·x becomes ¬x with the right-hand side raised by 1, and 2·x becomes x listed twice. Then `HybridPBEncoder.encode_sum_eq` from `scripts/z2_c3b/two_anchor_cnf.py`, streamed row by row. A JSON map gives each row's clause and aux-variable range.
- `opb_cnf_ov.py` (orbit-value). The orbit rows are encoded flat. For each other row and orbit, the terms are grouped by coefficient. A group of one variable is used as it is. A larger group G gets an indicator y ↔ OR(G), from the clauses (¬x ∨ y) and (¬y ∨ ⋁G). Given one option per orbit, the orbit's contribution to the row is Σ_c c·y_c, and that sum goes to `encode_sum_eq` with the same rewriting. The orbits are the leading rows that partition the variables, or, for the two-anchor T2 OPB, the rows labelled `*orbit`.
- N3's OPB (`make_n3_opb.py`: `lib.write_opb` of the rebuilt rows; 17,100 variables, 1,038 rows, `opb_matches` true). The raw rows of `rebuild_closed_star_case` are not column-sorted, and `write_opb` sorts them. The flat CNF of the OPB therefore is **not** `case0.cnf`: it has 651,413 variables and 2,826,394 clauses, against 651,291 and 2,825,967. Note 55's verdict does not carry over, and N3 was run on its own.

| CNF | Original vars | CNF vars | Clauses | sha256 (12) |
|---|---|---|---|---|
| c012 flat / ov | 48,000 | 1,592,112 / 116,884 | 6,388,056 / 1,135,388 | 85bc6c2a710a / 57fc42c44158 |
| k3_00 flat / ov | 10,368 | 391,482 / 33,774 | 1,650,714 / 283,836 | 71419031d34c / 7e1c508afd46 |
| t2_case0 flat / ov | 17,100 | 651,413 / 57,007 | 2,826,394 / 484,857 | e03b565dd952 / ea16a2b965c7 |
| gamma flat / ov | 4,590 | 158,590 / 74,188 | 631,191 / 299,011 | 6dac432cf7f4 / f3157b159cf2 |

**Self-test** (`selftest.py`, `run_selftest.sh`, `run_selftest_ov.sh`). Each assignment is judged by `rowcheck.py` (no OPB row violated) and by Kissat on the CNF plus one unit clause per original variable (rc 10 or 20).

| Set | Flat: agree / disagree / undecided | Orbit-value |
|---|---|---|
| Γ₃ point (`gamma.opb.point`) | 1 / 0 / 0, accepted by both | 1 / 0 / 0, accepted by both |
| 1,000 one-orbit mutations of the Γ₃ point (seed 44) | 1,000 / 0 / 0, all rejected | 1,000 / 0 / 0, all rejected |
| 100 random one-option-per-orbit, k3_00 (seed 45) | 100 / 0 / 0, all rejected | 100 / 0 / 0, all rejected |
| 100 random one-option-per-orbit, c000 (seed 46) | 100 / 0 / 0, all rejected | 100 / 0 / 0, all rejected |
| 100 random one-option-per-orbit, T2 case 0 (seed 47) | 100 / 0 / 0, all rejected | 100 / 0 / 0, all rejected |

Limit: the accepting direction was tested on one assignment, the Γ₃ point. Every other test assignment violates rows.

## 4. Gate 0 (prompt 44 §5.2–§5.3)

Limit 1,800 s wall clock for every run, Kissat at nice 10 (`gate_run.py`, `run_gate0.sh`, `run_gate0_ov.sh`, `run_p1_after.sh`). M1 wrote DRAT on N1–N3; drat-trim ran with `-t 20000 -c`. M2: `cpsat_run.py`, `num_workers = 6`, `random_seed = 1`, `max_time_in_seconds = 1800`, OR-tools 9.15.6755 (`~/conway_scratch/venv_cpsat`). Results: `gate0/results.jsonl`.

| Method | N1 k3_00 (parity count) | N2 c012 (C4 row) | N3 T2 case 0 | P1 Γ₃ (SAT) | Gate 0 |
|---|---|---|---|---|---|
| M1-flat | TIMEOUT 1,800.1 s, 1,444,449 conflicts | UNSAT 3.0 s, 0 conflicts; `s VERIFIED`, rc 0 | UNSAT 715.9 s, 1,803,550 conflicts; `s VERIFIED`, rc 0, 9,189 s, core 1,234,152 | TIMEOUT 1,800.0 s, 17,617,584 conflicts | **fail** (N1, P1) |
| M1-ov | TIMEOUT 1,800.1 s, 16,067,763 conflicts | UNSAT 0.2 s, 0 conflicts; `s VERIFIED`, rc 0 | UNSAT 11.6 s, 73,686 conflicts; `s VERIFIED`, rc 0, 174 s, core 204,126 | TIMEOUT 1,800.0 s, 17,249,608 conflicts | **fail** (N1, P1) |
| M2 CP-SAT | UNKNOWN 1,801.7 s, 4,681 conflicts | INFEASIBLE 2.1 s | not completed (stopped after N1 failed, §6) | UNKNOWN 1,800.8 s, 6,544 conflicts | **fail** (N1, P1) |

What each failure means:
- **N1** is LP-feasible, and its only known refutation is the 51-row parity count of note 43, which sums to even coefficients with right-hand side 63. None of the three methods found a refutation in 1,800 s. This is the regime note 36 §3.3 and prompt 44 §0 point to: the block-union parity at a 5-block gives 140, which is even. A method that cannot find the P′ count in this encoding is not expected to find a stronger one at (5,1). This reproduces the earlier failures in a third and fourth encoding: Kissat on the X-bit CNF (note 37 §2.2), RoundingSat without SoPlex (note 43), and e2 of note 55 §2.4.
- **N2** is decided before search in every method. In both CNFs the contradiction is a pair of complementary unit clauses from the C4 row (drat-trim: "found complementary unit clauses"), so N2 tests only that the encoders keep the row.
- **N3** is GF(2)-consistent and LP-feasible, and both Kissat encodings refuted it. This is the one regime where the orbit-value encoding is clearly faster: 11.6 s against 715.9 s, and 73,686 conflicts against 1.8 M.
- **P1** No method found the known point of the Γ₃ restricted system in 1,800 s: M1-flat after 17.6 M conflicts, M1-ov after 17.2 M, and CP-SAT after 6,544. HiGHS and RoundingSat had failed in the same way (note 37 §7.2, note 43). A SAT witness at a (5,1) class, the outcome prompt 44 §0 rates as useful, is therefore not expected from these methods either.

Proofs: M1-flat N1 proof 406,000,929 bytes and M1-ov N1 4,093,075,065 bytes, both deleted at TIMEOUT. N2 proofs 8,390,665 bytes (flat, sha256 `edeecde90fdb…`) and 2,856,370 bytes (ov), ovN3 29,783,150 bytes (sha256 `41b546a709a4…`), flat N3 623,229,003 bytes (sha256 `2929e90d3c51…`), deleted after `s VERIFIED` with rc 0 and the core written.

## 5. Deviations and incidents

- N3 under M1-flat is a new CNF, not `case0.cnf` (§3).
- After N1 failed, M2's N3 run was stopped at about 2 min to free threads for the orbit-value self-test. Its row has no verdict.
- At 13:38 another Claude session (scratchpad `f02d0f79…`) was running three Kissat processes (`l1_d0.cnf`, `l2_d0.cnf` at 3,600 s, `l1_plain.cnf` at 1,800 s). Stop rule §7.6 applied. The coordinator stopped its own CP-SAT P1 run, started at 13:37, and held the flat P1 run. Antonio chose to wait for the other runs to end. P1 for M2 and M1-flat then ran on a Mac without foreign solvers (`run_p1_after.sh`, which checks before each start). The foreign runs had ended by 14:10:21. CP-SAT P1 ran 14:10–14:40 and flat P1 14:40–15:10, each alone except for the flat N3 drat-trim (1 thread).
- The run used at most 7 solver threads of its own, except for the few seconds before the collision was noticed.

## 6. Proposal (not run, PENDING)

The gate shows that, in the encodings tried, neither CDCL nor CP-SAT finds a parity count over about 50 rows. A method for the (5,1) systems therefore needs parity reasoning of its own: for example, a CDCL solver with Gauss–Jordan elimination over XORs read off the encoding, with a proof format that drat-trim or a FRAT checker accepts. It would have to pass the same Gate 0, with N1 first. This is a proposal only, and the prompt that would run it is not written.

## 7. Status

| Item | State | Evidence |
|---|---|---|
| Encoders `opb_cnf.py`, `opb_cnf_ov.py` | EXPLORED: Python, self-tested, no Lean bridge | §3: 0 disagreements, 0 undecided over 1,301 assignments each |
| N2 c012 CNFs, flat and ov | PROVED at CNF scope, those CNFs only | Kissat UNSAT; drat-trim `s VERIFIED`, rc 0 |
| N3 T2 case 0, ov CNF (sha256 `ea16a2b965c7`) | PROVED at CNF scope, that CNF only | Kissat UNSAT 11.6 s; drat-trim `s VERIFIED`, rc 0, core 204,126 |
| N3 T2 case 0, flat CNF (sha256 `e03b565dd952`) | PROVED at CNF scope, that CNF only | Kissat UNSAT 715.9 s; drat-trim `s VERIFIED`, rc 0, core 1,234,152 of 2,826,394 |
| N1 k3_00 (P′ K-degree 3, option form) | EXPLORED: refuted by the Python-checked parity certificate of note 43 (`verify_cert.py`); Theorem P′ itself is PROVED (choice-free) in Lean; no method here refuted the CNF | §4: three TIMEOUT/UNKNOWN at 1,800 s |
| N2 / N1 under CP-SAT | EXPLORED | no certificate |
| Gate 0 | failed by all three methods | §4 |
| The 299 untwisted (5,1) classes | PENDING | none run (§7.1 of prompt 44) |
| Even-block law (no line through a has K-degree 1) | PENDING | — |
| r00–r07 | PENDING | no type removed |
| hZ2 | PENDING | — |

Tools: Kissat 4.0.4 (`/opt/homebrew/bin/kissat`), `--time` wall-clock seconds, nice 10; drat-trim `~/conway_scratch/tools/drat-trim/drat-trim`, `-t 20000 -c`, the `s` line read with CR removed; OR-tools 9.15.6755 under Python 3.12.10. Scripts in `scripts/z2_eb_exact/`: `opb_cnf.py`, `opb_cnf_ov.py`, `rowcheck.py`, `selftest.py`, `cpsat_run.py`, `gate_run.py`, `make_n3_opb.py`, `t2_core_rows.py`, `core_rows.py`, `run_selftest.sh`, `run_selftest_ov.sh`, `run_gate0.sh`, `run_gate0_ov.sh`, `run_p1_after.sh`. No claim of novelty is made.
