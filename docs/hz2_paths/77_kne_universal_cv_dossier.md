# Note 77. Universal K ≠ ∅ (r01–r28): dossier against the COMPUTATIONALLY VERIFIED criteria

Date 2026-11-22. Branch `feat/aut-trivial-reduction` (written on HEAD `ecd9852`; the Lean modules below
were committed with this note). Machine: omarchy, `~/conway_kit/kne_cert_20261121`. Sources:
`scratch/kne_audit_20261122/` (AUDIT.md, RULES.md, AUDIT_UPDATE.md; AUDIT.md, RULES.md, `ordctl/` and
the `#print axioms` output of the nine modules are archived in `proofs/z2_kne_catB_audit/`), `scratch/handoff_kne_criterion3_20261122.md`, the Gemini
package `r01_attack/` (below, §0), the two Gemini terminal transcripts, the omarchy logs.

**Status: COMPUTATIONALLY VERIFIED (2026-11-22 20:30), not PROVED.** Claim: no flip-invariant
Conway residual has a kind-2 (K) edge, i.e. the K-types r01–r28 admit no residual. The label rests
on the catalog-B dual run (§3.1, run 2: both engines 0 solutions on all 259,111 blocks, Engine A
`cap=0`, final manifest 83/83 OK, `verify rc=0`) and on the judgement of §5 for criteria 2 and 3,
accepted by Antonio on 2026-11-22. The caveats of §2.1, §2.2 and §5 stay part of the label. The
Lean hook `Z2KNonEmptyHook` takes this claim as the hypothesis `NoKEdge` (§7); the computation
itself is not checked in Lean. hZ2 is still
PENDING: K = ∅ (r00) is open. Until 20:30 the status was EXPLORED; the checklist below keeps the
history.

Path prefix `r01_attack/` = `/Users/antoniomachuca/.gemini/antigravity-cli/brain/ae1de154-14d6-4af8-8575-ece2a3646aa6/scratch/no_iso_attack/theory/r01_attack/`.
Figures below were recomputed from logs or files on 2026-11-22 unless marked "not rechecked".

## 1. Scope and status

* Claim: no `QuotientSystem Q S` coming from a flip84-invariant Conway residual has an edge `c`
  with `Q (lo c) (hi c) = 2`. After relabelling the edge sits at orbits (o0, o1) = (0, 1); the
  rest is split `B_K(2) ∪ A(10) ⊔ B(10)`, with A given by `Q o0 z = 1`, B by `Q o1 z = 1`.
* Computation: 9 canonical cases (A(10), η), 259,111 canonical `B_K(2) ∪ A(10)` blocks in all,
  each to be refuted by an exhaustive search over the B(10) ∪ R orbits.
* Status of the neighbouring K-types is unchanged: r06, r07, r08–r28 have their own certificates
  (notes 54, 75, 76); r00 is PENDING. The universal run covers r01–r28 at once, so it overlaps
  those; it is not needed for them and does not replace their certificates.
* A Gemini terminal table labelled r02 and r03 "COMPUTATIONALLY VERIFIED". **Not accepted here**
  (§6): `Z2R02Reduction` and `Z2R03Reduction` prove rules only, not catalog completeness, and the
  `Z2R02Reduction` docstring still says PENDING.

## 2. Reduction chain (Lean)

All files in `Conway/`, all untracked. Axiom sets: from `lake env lean -M1536 -j1 Conway/<F>.lean`
run today (marked "run") or from `scratch/kne_audit_20261122/build2_Z2KNonEmptyReduction.txt`
(lake build 13:17, after the last edit of the file at 12:58; marked "log"). No `Classical.choice`,
no `sorryAx` anywhere in the listed output. Every item is **PROVED (choice-free)** unless stated.

| Module (sha256 prefix) | What it gives | Axioms | Source |
|---|---|---|---|
| `Z2KNonEmptyData` (`adeae619`) | witness tables: 3,436 valid A(10) subsets of D₀₁ → 9 classes; 50 (So)-valid η → 9 (A, η) cases; `canA9`, `cases9Data` | 16 × [propext], 2 × none | log |
| `Z2KNonEmptyReduction` (`a6350a18`, 1924 lines, 66 `#print axioms`) | `Q01_R_zero`, `S1_D01` (A ⊔ B split, 4 per line), `no_internal_K_edge`, `row_sum_A_Q`, `row_sum_A_S`, `cross_AB_QS`, `cross_R_QS`, `AB_line_count`, `WLOG_K_edge_to_01` (any K-edge to (0, 1)), A-mask coverage (`maskFrom_mem_walkA`, `allValidA_witness`, `actOrb_piOf_D01`), `canA_so_*_dead`, `eta_ok_*`, `stab_preserves_case`, `QS_pointwise`, `pair_bounds_US`, `diag_counts_US`, `line_rows_and_pt_bound`, `So_B_line`, `b1_gauge_quad`, `b1_gauge_U22`, `b1_gauge_U22_complete` | 46 × [propext, Quot.sound], 19 × [propext], 1 × none (66 lines; the log shows 84 with Data's 18 included) | log |
| `Z2KNonEmptyGlue` (`9cd89145`, 1101 lines) | **`exists_canonical_case9`**: every `FlipConway X` with some K-edge relabels to `X'` with `Q X' o0 o1 = 2`, `Sg X' o0 o1 = 0`, A = `canA9[(cases9Data[c9]).1]`, η = `(cases9Data[c9]).2` for some `c9 : Fin 9`. Also `exists_canA9`, `isSoValidMask_of_canA9` | 24 lines, all ⊆ [propext, Quot.sound]; `exists_canonical_case9`: [propext, Quot.sound] | run (6.1 s, 2 unused-simp warnings) |
| `Z2KNonEmptyRules` (`6f8bb06c`, 69 lines) | `row_sum_B_Q` (B-row sum 3), `Q_two_B_Mq` (Q = 2 inside B ⇒ Mq ≤ 1) | [propext, Quot.sound] | run (4.5 s) |
| `Z2KNonEmptyStab` (`a61afd2b`, 255 lines) | the 46 Stab actions of the 9 cases are realised by explicit `piOf p f f0 f0` (`stab_ok_c0..8`, kernel); `stab_transform`: each maps a residual of the case to a residual of the same case, block `Q'(Aᵢ,Aⱼ) = Q(A_perm i, A_perm j)`, `S' = εᵢεⱼ S(…)`, as in `canonicalize_and_stab`; `stabData_eq` | `stab_transform`, `stab_ok_c*`: [propext, Quot.sound]; `stabData_eq`: [propext] | run (13.6 s) |
| `Z2CD08` (tracked) | PSD/rank contradiction lemmas for M_sS, M_rS, M_sQ, M_rQ; `tr_sS = 28·15`, `tr_sQ = 14·15`, `tr_rS = 21·20`, `tr_rQ = 105·20`, `rank_contra` | per file | not rerun |
| `Z2Quotient` (tracked) | `quotient_forward`, `Q_two_unique` and the quotient laws (U)/(S) | per file | not rerun |

Notes on this table.

* The `Z2KNonEmptyReduction.lean` on disk is not the file that AUDIT.md and the handoff cite. They
  cite sha `cdbf2f90…` (611 lines, 32 theorems, copy at `r01_attack/` and at the top of the omarchy
  run directory). The repository copy has grown by 1,315 changed lines (Gemini terminal, 12:30–12:58).
  AUDIT.md's axiom census (31 lines) refers to the old file; for the old file `lean_out.txt` holds
  32 axiom lines (16 [propext, Quot.sound], 15 [propext], 1 none).
* `Z2KNonEmptyReduction` imports `Z2R02Reduction`, so that untracked module is in the dependency
  closure. `Z2NoIsoTheory`, `Z2R03Reduction` and `Z2CppBridge` are not.
* **Z2CppBridge scope.** The name suggests a bridge between the C++ engines and Lean. It is not.
  Its docstring and statements concern r00 (K = ∅): `no_r00_of_CppKEmpty_AllKneser`, the
  anchor-partner lemmas (`wstar_*`, `u0_*`) over `Z2AnchorC2`/`Z2KneserPair`; "C++" refers to the
  Problem C″ solver of the r00 line. It covers none of the K ≠ ∅ engine inputs and no file format.
  **No Lean module parses or models the engine input files** (`catB_9cases.txt`, `catB_catalog.txt`).
  The tie between file and Lean is by checks outside Lean, listed in §3.2.
* `Z2NoIsoTheory` (22 theorems per Gemini; not rerun) is, per the kne-auditor, where the exact
  integer divisions ÷2, ÷4 of Engine B Stage 1 are proved. It is not imported by the K ≠ ∅ chain.

### 2.1 What the chain does not cover

1. Completeness of the catalog generator. `step3_enum_catB.cpp` is a DFS over (Q_AA, S_AA) blocks
   under rules that have Lean derivations; that the DFS emits every block satisfying those rules
   is established by code review, Gate 0 controls and the A/B catalog agreement (§3.2), not by Lean.
2. Correctness of the Bareiss PSD/rank routines (`cd08_exact_13.cpp`, `is_psd_rank_exact` and the
   Stage 2 factoriser). Code review and controls only.
3. The "second-line ordering" of Engine B Stage 2 and the B(4) same-line ordering of Engine A.
   Code review: bijective permutations of the branch order, no pruning, no symmetry cut
   (`engineB_exact_dfs.cpp:460–488`, `k_nonempty_engineA_v2.cpp:562–586`). No Lean statement.
4. The b1 gauge S(o1, B_ord[0]) = +1. Lean: `b1_gauge_U22_complete`, at the level of the 22-orbit
   array {o0, o1} ∪ D₀₁ (an S′ with the same Q, S′ o1 w0 = 1, same off-row entries, and the
   (U)/(S)/CD08 quantities on every subset of U22 unchanged). It does not produce a
   `QuotientSystem Q S′` on all 42 orbits. The step to the full system rests on the engines not
   reading the (o1, R) entries (docstring of the theorem; confirmed by reading code in the audit),
   not on a Lean statement.
5. Orbit numbering, η convention (`η = Sg o0 o`) and the geometry matrices E, g, Mq, G as read by
   the C++ code versus the Lean definitions. Checked by byte comparison (§3.2), not formalised.

### 2.2 Branch ordering and b1 gauge in Engine B Stage 2 (Claude, 2026-11-22 afternoon)

* **Soundness of the ordering.** Stage 2 assigns the B orbits in the order `perm` (on-line
  orbits of the second-best line first; `engineB_exact_dfs.cpp:460–488`). At each node it checks:
  (U)/(S) pair bounds and parity with the sums restricted to the orbits already placed; line caps
  and the point bound with the same partial sums; B-degree ≤ 3; at most one Q = 2 per row; the
  (So) prefix test |Σ_placed g·S(o1,·)| ≤ (# unplaced on the line); CD08 PSD and rank caps on
  the placed prefix. Each test is a necessary condition for **any** subset of placed orbits:
  `pair_bounds_US` and `line_rows_and_pt_bound` are quantified over an arbitrary `inT : Fin 42 →
  Bool`; CD08 is hereditary to principal submatrices; the (So) prefix test follows from
  `So_B_line` (four ±1 terms summing to 0). So the order cannot remove a solution.
  Not a separate Lean theorem about the C++ loop: the C++ tests are instances of these lemmas by
  reading the code.
* **Experiment (`scratch/kne_audit_20261122/ordctl/`, `ctl.cpp` = engineB_exact_dfs.cpp + compile
  switches, 11 survivor blocks of catB, all CD08 rules on).** Reversing or rotating the first 4 or
  5 orbits changes the node counts at depth 4/5 slightly (e.g. block 0: d4 2196 → 2205, 2174).
  Reason: the partial-sum checks for a pair are made when the later orbit of the pair is placed,
  so their strength depends on the order. This is expected and sound (previous bullet). It also
  means that set-invariance of node counts is **not** a valid test of this engine.
* **b1 gauge, positive invariance control.** Without the gauge filter, d4 and d5 are exactly twice
  the gauged counts on all 11 blocks, in the original order and with the first 4 orbits reversed
  (so with the gauge placed on two different B orbits): e.g. 2196/4392, 34/68, 9888/19776. The
  counts are nonzero (sum d4 = 48,212), so this is a positive test of the gauge and of the DFS
  enumeration below depth 6. It does not reach depth 10 (all d6 = 0 here).
* Engine A's B(4) ordering was not tested in this way; same argument by code reading.

## 3. Computation

### 3.1 Runs

| Run | Inputs | Result | Evidence |
|---|---|---|---|
| **Run 1** (done 2026-11-22 08:02) | `r01_9cases.{txt,json}`, `bk_a10_catalog.txt` (catalog A, sha `060c3e59…`) | Engine A and Engine B both 0 solutions | `full_run_logs/` |
| **Run 2, Engine B** (12:03–19:21) | `catB_9cases.*`, `catB_catalog.txt` (catalog B recoded) | 0 solutions, 259,111 blocks | `indep_catB_run/` |
| **Run 2, Engine A** (19:21–20:13) | same inputs as run 2 Engine B | 0 solutions, 259,111 blocks, `cap=0` | `engineA_catB_run/` |
| **Final manifest** (20:13) | 83 files: binaries, `libcd08_exact_13.so`, sources, inputs, shards, logs, provenance | 83 × OK, `verify rc=0` | `final_manifest_catB/` |

Run 1.

* Engine A (`k_nonempty_engineA_v2`, binary sha `61984712…`, source `73144925…`):
  `COMPLETE range=[0,259111) processed=259111 sols=0 empty=23490 d4=361059341 d5=952102 d6=1751
  exact_cert=5151102 cap=0 elapsed=3075.70s`.
* Engine B Stage 1, 16 shard `TOTAL` lines summed by script: empty 19,770 + Farkas 220,125 +
  survivors 19,216 = 259,111, `unver=0`; survivors file 19,216 lines, no repeated block id.
* Engine B Stage 2: `ENGINE B STAGE 2 COMPLETE: blocks=19216 sols=0 tot_d4=239130082
  tot_d5=705137 tot_d6=161 tot_gmp=690184729 elapsed=24196.60s`.
* Manifest `FULL_RUN_SHA256SUMS.txt` (18 entries): re-verified today, 18 × OK. It hashes sources,
  inputs and the logs listed in the file; it does not hash the compiled binaries, the Stage 1
  shard files, `master.log`, `catA_vs_catB.log` or any Lean file.
* "EXACT DUAL-ENGINE AGREEMENT … DIFF=0" in `master.log` compares only the two totals (0 and 0).
  With both totals 0 the per-block outcome agrees (both refute every block); no per-node figure is
  compared. Engine A's `empty=23490` differs from Stage 1's 19,770 by design (Engine A applies the
  line-used test inside option generation; Stage 1 does it inside the LP), as explained by the
  kne-auditor from the 1,000-block cross run (101 vs 110 empty). Not a disagreement.
* **Run 1 is not tied to the Lean glue.** `exists_canonical_case9` is stated for `cases9Data`, which
  equals the catalog-B cases (checked below). `r01_9cases.json` lists other A representatives
  (canA_idx 2, 3, 5, 7 with A orbits starting [25, 26, 28, 29], [24, 26, 28, 29], [22, 24, 26, 28],
  [23, 25, 26, 28]; `canA9` in Lean starts [22, 23, 24, 25 …], [22, 24, 26, 28 …]). Run 1 is a
  valid exhaustion of its own catalog; nothing in Lean says that catalog covers all residuals.

Run 2, Engine B (log `indep_catB_run/`).

* Stage 1 (finished 12:35): shard `TOTAL` lines sum to empty 19,770 + Farkas 220,125 +
  survivors 19,216 = 259,111, `unver=0`; 19,216 survivor lines, no repeated id. The totals equal
  run 1's, as they should if the two catalogs are bijective (§3.2); the survivor files differ.
* Stage 2 (finished 19:21:52): `ENGINE B STAGE 2 COMPLETE: blocks=19216 sols=0 tot_d4=239247056
  tot_d5=708943 tot_d6=162 tot_gmp=689404673 elapsed=24399.93s`; no progress line has `sols>0`.
  `CATB_RUN_SHA256_VERIFY.log`: every entry OK.
* Engine A on catB (`engineA_catB_run/`, 19:21:59–20:13:33): `COMPLETE range=[0,259111)
  processed=259111 sols=0 empty=23490 d4=361111942 d5=956107 d6=1752 exact_cert=5149569 cap=0
  elapsed=3093.77s`; no progress line has `sols>0`; `empty=23490` equals run 1, as predicted.
  Binary and source hashed OK in `master.log`.
* Final manifest (`final_manifest_catB/`, 20:13:57): 83 entries, `FINAL_CATB_VERIFY.log` 83 × OK,
  `verify rc=0`. Binary hashes: `k_nonempty_engineA_v2` `61984712…`, `engineB_exact_dfs`
  `50aeaa25…`, `libcd08_exact_13.so` `dea59bca…` (as in §4.2). The six Lean files in
  `provenance_20261122/lean` have the same sha256 as the committed repository files (commit
  `72bba20`).
* Engine A smoke test, before the full run:
  Smoke test (Claude, 2026-11-22 ~15:00, `engineA_catB_smoke/`, blocks [0, 50), 1 thread, nice 19):
  `COMPLETE range=[0,50) processed=50 sols=0 empty=1 … exact_cert=1136 cap=0 elapsed=74.59s`.
  The parser (`k_nonempty_engineA_v2.cpp:847–873`: 4 geometry blocks, `ncases`, per case 5 header
  ints, A(10), η(10), 20 ints per Stab action; catalog lines `ci canA eta` + 45 codes) consumes
  exactly the 5,262 tokens of `catB_9cases.txt`, and the 9 A/η lists it reads equal
  `catB_9cases.json` (python check). An `empty` different from 23,490 on the full run would be a
  signal to investigate, not a verdict.

### 3.2 Catalog B and its ties to the Lean data

* Generators (all hashed, 11/11 OK on omarchy `GENERATORS_SHA256SUMS.txt`, and 18/18 OK in
  `provenance_20261122/SHA256SUMS.txt`, both re-verified today): `step1_geom.py` (`c627b730…`),
  `step2_cases.py` (`1f9b96b4…`), `prep_cases9.py`, `step3_enum_catB.cpp` (`b4b7e756…`),
  `compare_catA_catB.py`; catalog A: `enum_bk_a10.cpp` (`e03b2b40…`). The sha values match the
  Mac copies (checked today).
* Catalog B is generated from `Conway/Z2Quotient.lean` and `Conway/Z2CD08.lean` definitions by
  separate code: Q_AA first (3-regular, even CD08) then S_AA (odd CD08, (S) bounds), against
  catalog A's row-by-row fill with partial (U)+(S)+CD08 (kne-auditor). Neither generator reads a
  Lean file; the "from the formal definition" is by transcription of the definitions.
* `compare_catA_catB.log`: geometry (E, g, Mq, G) equals `r01_9cases.json` bit for bit; per-case
  canonical counts A = B (sums recomputed: 259,111) and labelled in-case counts A = B (sum 754,028)
  with `diff(A-B) = diff(B-A) = orb_mismatch = 0`. Case map B→A: 0→1, 1→0, 2→2, 3→4, 4→3, 5→5,
  6→6, 7→7, 8→8; stabiliser sizes 2, 4, 2, 2, 2, 20, 4, 2, 8 (sum 46 = number of actions in
  `stabData`). `cat_B_report.log`: total generator time 3,877.29 s, one core.
* `catB_catalog.txt` (sha `c4a4303e…`) is an exact recoding of `cat_B_bk_a10.txt` (sha `5e1932cb…`,
  259,113 lines = 2 comment lines + 259,111 blocks): re-recoded today with a separate script
  (codes 0/1/2/3 = (Q,S) = (0,0), (1,−), (1,+), (2,0)); the output sha equals omarchy's file.
* `catB_9cases.json` equals Lean: parsed today, its 9 `A_orbits` and `eta` lists equal
  `canA9[(cases9Data[i]).1]` and `(cases9Data[i]).2` for i = 0..8; the 9 stabiliser lists have
  46 actions in all, as in `stabData`.
* Not rechecked by me: geometry matrices equal to the Lean E, g, Mq, G (Claude's byte check of
  2026-11-22, RULES.md); `cases9_input.txt` (what step3 consumed) equals `cases9.json`; CD08
  coefficients αsS, αsQ, αrS, αrQ and rank caps r_max = {15, 15, 20, 20} equal `Z2CD08` (RULES.md).

### 3.3 Engine properties

* Engine A: FE_UPWARD outward-rounded intervals, `verify_fe_upward()` aborts at runtime if
  `fesetround`/`fegetround` fails (also in each worker), exact `int64`/`__int128` (guard 2⁶¹)/GMP
  Bareiss rank certification whenever the best pivot is ≤ 1e-12 and whenever interval rank and
  exact rank disagree. Compile flags `-O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math
  -frounding-math` (`run_full_kne_dual.sh:60`). `objdump` of the omarchy x86_64 binary: 0
  `vfmadd/vfmsub/vfnmadd/vfnmsub` instructions (checked today; the script's own audit gives
  FMA_COUNT=0 for 4 binaries).
* Engine B Stage 1: `engineB_farkas.py` finds a dual ray with HiGHS (floating point), rescales to
  integers and rechecks `yᵀA ≥ 0`, `yᵀb < 0` exactly in Python integers; the CD08 column tests
  all run in `libcd08_exact_13.so`.
* Engine B Stage 2: `engineB_exact_dfs`, exact `int64`/`__int128`/GMP Bareiss.
* `objdump` today on omarchy: `libcd08_exact_13.so` has no floating-point arithmetic
  instruction (the one `xmm` hit in my regex is `pxor`, an integer zeroing); `engineB_exact_dfs`
  has 2 `divsd` and 2 `cvtsi2sd` (the `std::chrono` wall-clock print); 0 FMA in all four binaries.
* Source independence: no project-local `#include` in any of the C++ files (system headers only);
  `engineB_farkas.py` imports numpy, highspy, scipy, ctypes. Engine A and Engine B share no
  source file or library.

## 4. Criterion table

| # | Criterion (AGENTS.md §2.2) | Status | Evidence / what is missing |
|---|---|---|---|
| 1 | Rigorous arithmetic | **Met for the code as run; re-audit of run 2 pending** | §3.3. Exact integer/GMP everywhere except Engine A's certified intervals; the exactness of the Bareiss routines is code review (kne-auditor, kne-reauditor, Gemini terminal gap-5 review), plus Gate 0 including the tiny-pivot and 1000·I₁₆ GMP-overflow controls. The five blockers of the kne-auditor (`r01_attack/AUDIT_REPORT.md`) were fixed before the run. I did not line-review the Bareiss routines for this note. |
| 2 | Two independent implementations, per-case agreement | **Met (judgement of §5, accepted)** | Run 1 and run 2: both engines 0 solutions on every block. Agreement is per block outcome. |
| 3 | Audited reduction; instances regenerated from the definition | **Met by judgement for the catalog-B route (§5)** | §2 and §3.2. Open inside the judgement: §2.1 items 1, 2, 4, 5. |
| 4 | Positive and negative controls for all active rules | **Partly met; two items pending** | Gate 0 (§4.1). No positive control at the target (none exists: the target is open). Rules with no natural positive instance must be covered in Lean: covered for the glue, Stab, row/line/pair rules, and b1 at U22; Stage 2 ordering: every node test is an instance of the ∀-`inT` lemmas; b1 gauge: exact factor-2 positive control (§2.2). Engine A's B(4) ordering: code reading only. |
| 5 | Complete reproducibility on disk | **Met** | §4.2: final manifest 83 × OK; Lean files committed (`72bba20`). |

### 4.1 Controls (criterion 4)

* Engine A, `full_run_logs/gate0_engineA.log`: PASS for the Blocker-2 tiny-pivot control
  (S₀₀ = 1.56e-14), the Blocker-3 `1000·I₁₆` GMP-overflow control, and for Γ₃, Γ₄, Γ′, BvLS
  (n = 20 → 38, all four CD08 matrices, original and b1-flipped gauge, plus 2 fault injections
  each); final line `ALL ENGINE A CRITERION 4 CONTROLS PASSED (exact_fb=74, 0 false rejections,
  100% fault detection)`.
* Engine B, `gate0_engineB.log`: PASS for `ExactBareissState40` edge cases, the `libcd08_exact_13`
  C ABI, and Γ₃, Γ₄, Γ′, BvLS (38×38 GMP, 8 fault injections each); final line
  `ALL ENGINE B CRITERION 4 CONTROLS PASSED (gmp_promotions=592)`.
* `r01_attack/gate0/gate0_controls_363.log` (Mac): 363 control records (Paley(9) 9, Γ₃ 27, Γ₄ 81,
  Γ′ 3, BvLS 243), identities (a)–(h) on 16,671 K-edges, 0 violations. Control files:
  `m11_controls_BKA.txt` (sha `7f5545be…`).
* 1,000-block stratified cross run before launch (logs on the Mac): Engine A `1000 blocks, sols=0,
  capped=0, exact_cert=66922, 278.13s`; Engine B Stage 1 101 + 804 + 95 = 1,000, `unver=0`;
  Stage 2 `blocks=95 sols=0 … elapsed=518.57s`.
* Limits: the controls are the m = 11 analogues and Paley(9), grown to the 38-wide arrays; they do
  not contain the nine target cases. They exercise the rule code and the arithmetic; they do not
  show that every target block is generated.
* Python-Bareiss spot checks of `libcd08_exact_13`: two figures exist and neither has a log on
  disk (searched under `r01_attack/`, the engine B directory, the Gemini brain tree, and the
  transcripts). `backtracking.txt` (noiso-theory) says "1692/1692 exact match vs pure-Python
  Bareiss, 0 diffs". The kne-reauditor message says 4,255 candidates (993 accepted, 3,262
  rejected) on four catalog blocks (lines 0, 17, 50, 53890), 0 mismatches. **Both are agent
  statements only.** The second is a spot check on four blocks, not an exhaustive equivalence.

### 4.2 Reproducibility (criterion 5)

Done: sources, inputs and logs of run 1 are hashed and re-verified (18/18); generators hashed
(11/11) and copied with the six Lean files to `provenance_20261122` (18/18; the Lean copies match
the repository files); compiler flags are in `run_full_kne_dual.sh` (sha `2380c1df…`), which is in
the run 1 manifest.

Missing at noon, closed at 20:13 by `final_manifest_catB/` (83 × OK) and commit `72bba20`:

1. The post-run manifests of run 2 (`CATB_RUN_SHA256SUMS.txt` + verify log; the Engine A one).
   `run_engineB_catB.sh` writes the former, and it hashes inputs, sources and three logs but not
   the shard files, the compiled binaries or `libcd08_exact_13.so`. The Engine A script hashes its
   binary and source. A manifest of the binaries and the shared library on omarchy (today:
   `libcd08_exact_13.so` `dea59bca…`, `k_nonempty_engineA_v2` `61984712…`, `engineB_exact_dfs`
   `50aeaa25…`) should be added.
2. The Lean modules are untracked in git. The omarchy copy of `Z2KNonEmptyReduction.lean` at the
   run directory top is the old file (`cdbf2f90…`); `provenance_20261122/lean` has the current one
   (`a6350a18…`). `Z2R02Reduction` (imported) is in `provenance`; `Z2CD08` and `Z2Quotient` are not.
3. An audit of the final manifests against disk, after both runs end.

## 5. Judgement on criteria 2 and 3 (Claude's judgement, not a proof)

This section records a judgement made while preparing the dossier. It is a reading of the criteria,
not a mathematical result and not an audit sign-off.

**Criterion 2: judged MET once both engines finish on catalog B with 0 solutions.**

* Engine A (`k_nonempty_engineA_v2.cpp`) is one DFS with certified interval Schur complements and
  exact rank certification. Engine B has two stages: Stage 1 builds exact integer Farkas
  certificates over the 42-orbit linear system (U-block of the quotient equations, the 30 exterior
  orbits as unknowns, plus diagonal Q counts and line rows), which is a different algorithmic
  formulation; Stage 2 (`engineB_exact_dfs.cpp`) is a GMP Bareiss DFS over the survivors. The two
  engines share no source file or library (§3.3). Engine A decides every block by search, without
  Stage 1; the per-block outcome of Engine B depends on Stage 1 and Stage 2.
* Evidence of the exhaustive per-case match: run 1 already has 0 against 0 in all 259,111 blocks,
  and the Stage 1 classification totals are the same on both catalogs.
* Caveat: Engine B Stage 2 uses the same rule design as Engine A (same constraints, coded
  independently). The agreement is per-block outcome (0 solutions on each block), not per node,
  and the node counts differ (Engine A `d4=361,059,341`, Stage 2 `239,130,082` on survivors only).
* Residual input sharing: both engines will read the same case file and catalog on run 2. That
  input is generated independently of catalog A and matched against it bijectively, which is what
  the shared-input worry of AUDIT.md was about.

**Criterion 3: judged MET for the catalog-B route.**

* Every pruning rule and symmetry cut has a Lean derivation (table in `RULES.md`, theorems in §2):
  the case split by `exists_canonical_case9`, the Stab cut by `stab_transform` and `stab_ok_c*`,
  the row/line/pair rules by `row_sum_*`, `QS_pointwise`, `pair_bounds_US`, `diag_counts_US`,
  `line_rows_and_pt_bound`, `So_B_line`, the CD08 rank caps by `Z2CD08`, the gauge by
  `b1_gauge_U22_complete`.
* Catalogs A and B were generated by separate code from the definitions and agree bijectively:
  259,111 canonical blocks and 754,028 labelled in-case blocks, 0 differences.
* Caveats: (i) the generators were written from the Lean definitions by transcription, not by
  machine extraction, and catalogs A and B implement the same block definition; (ii) completeness of
  the generator DFS and exactness of the Bareiss routines are covered by code review, Gate 0 and
  the A/B agreement, not by Lean (§2.1 items 1, 2); (iii) the b1 gauge is Lean-proved at U22, and
  the passage to the full system is by code reading (§2.1 item 4); (iv) the engine input formats
  are not modelled in Lean (§2). Under the strictest reading of "has a proved mathematical
  derivation", items (iii) and (iv) could be held against the criterion.

If this judgement were not accepted, the fallback is as before: the result stays EXPLORED.

**Accepted by Antonio on 2026-11-22**, conditional on the catalog-B runs: both engines `sols=0`
on all 259,111 blocks (Engine A `cap=0`), and the final manifest `verify rc=0`. Until those are
audited the status stays EXPLORED.

## 6. Corrections of earlier claims

* **The claim "zero sorry … PROVED (choice-free)" for `Z2KNonEmptyGlue.lean` is false according to
  the current state of the repository** (as of its first version). The original file (kept as
  `scratch/kne_audit_20261122/Z2KNonEmptyGlue.gemini_orig.lean`, sha `a601c5ba…`) did not compile:
  `Z2KNonEmptyGlue_chk.log` (rc 1) has 30 lines `error:`; AUDIT.md says 32, which I could not
  reproduce from the log. In that log `exists_canonical_case9` is printed with axioms
  `[propext, sorryAx, Classical.choice, Quot.sound]`. The repaired file (`9cd89145…`) compiles with 0
  errors, and `exists_canonical_case9` has axioms `[propext, Quot.sound]` (re-run today).
* **"r02 and r03 COMPUTATIONALLY VERIFIED"** (Gemini terminal table; `AUDIT_UPDATE.md` §4 for r03):
  not accepted in this note. `Z2R02Reduction` states its own scope (rules only; completeness of
  the 131,770-block catalog is not in Lean); the same holds for `Z2R03Reduction` (101,601 blocks).
  This note does not re-audit those runs.
* **"Gap 2 closed"** in the Gemini terminal: no, as of 12:30 it was open; it closed only with the
  Claude repair of the glue (13:35). That glue covers catalog B's cases, not run 1's.
* **Dual-engine agreement** in `master.log` is a comparison of two totals (0 = 0), not a per-block
  diff. Both engines happen to refute every block, so no disagreement can exist; the line is not
  evidence of more than that.
* **Z2CppBridge** is listed in the handoff among the modules to land. It belongs to r00 and has
  no role in this dossier (§2).
* The two Python-Bareiss figures (1692 and 4,255) are unlogged agent statements (§4.1).

## 7. Steps (closed 2026-11-22 20:30)

1. Engine B run 2: done, `sols=0`, verify log all OK.
2. Engine A on catalog B: done, `processed=259111 sols=0 cap=0`, `ENGINEA_CATB_SHA256SUMS.txt`.
3. Criterion 4: Stage 2 ordering by the ∀-`inT` lemmas, gauge by the factor-2 control (§2.2);
   Engine A's B(4) ordering by code reading.
4. Criterion 5: final manifest 83 × OK; the nine Lean modules committed in `72bba20`.
5, 6. Engine input format vs Lean, and the b1 gauge beyond U22: not formalized. Accepted under the
   judgement of §5 (byte checks archived; gauge argument plus control).
7. Sign-off: audit of the runs by Claude (not the author of the engines), acceptance by Antonio.

Lean hook (added 2026-11-22 evening): Conway/Z2KNonEmptyHook.lean states the claim as
`NoKEdge`, proves `noKEdge_of_cases9` (it suffices to exclude the nine catB cases) and
`noInvolution_of_noKEdge_cnfKE` / `noInvolution_of_cases9_cnfKE` (hZ2 from `NoKEdge` and the 12
K = ∅ subcase CNFs), PROVED (choice-free) as implications, axioms [propext, Quot.sound]. The
hypothesis `NoKEdge` is what this note verifies computationally; it is not proved in Lean.
Not done: r00 (K = ∅).

## 7a. Plan: from COMPUTATIONALLY VERIFIED to PROVED (agreed 2026-11-22, not started)

The aim is to make `NoKEdge` PROVED in Lean, so that r01–r05 close in the kernel and hZ2 rests on
r00 alone. Three pieces have to be checked by the kernel:

1. The catalog: a Lean enumerator of the canonical blocks per case, with a proof that it lists
   every block allowed by the proved rules (gap (a) of §2.1). The C++ generator took 3,877 s and
   tested about 2.3·10⁸ Q candidates and 4.0·10⁸ S candidates, most with a CD08 test.
2. The 220,125 Farkas refutations: integer certificates yᵀA ≥ 0, yᵀb < 0, with the LP rows
   derived in Lean.
3. The 19,216 Stage 2 blocks: a search tree of about 2.4·10⁸ nodes (`tot_d4`) with exact PSD and
   rank tests; each PSD failure needs a checkable witness (e.g. v with vᵀMv < 0).

First step: a local pilot (Mac or omarchy) that kernel-checks one catalog slice (one A, one η of
one case) and one surviving block, to measure the kernel cost against the C++ run. The guessed
slowdown of 100–1000× is not measured. Only after that: whether a large cloud machine is needed.
The main cost is expected to be the formalization of a verified enumerator and checker, not the
compute.

## 8. Reproduction commands

```bash
# Lean, one module per run, from the repo root (times on the Mac, 2026-11-22)
lake env lean -M1536 -j1 Conway/Z2KNonEmptyRules.lean 2>&1 | grep axioms   # 4.5 s
lake env lean -M1536 -j1 Conway/Z2KNonEmptyStab.lean  2>&1 | grep axioms   # 13.6 s
lake env lean -M1536 -j1 Conway/Z2KNonEmptyGlue.lean  2>&1 | grep axioms   # 6.1 s
# Reduction and Data: read from the lake build log
grep -E "Conway/(Z2KNonEmptyReduction|Z2KNonEmptyData)\.lean" \
  scratch/kne_audit_20261122/build2_Z2KNonEmptyReduction.txt \
  | grep -o "depends on axioms: \[.*\]\|does not depend on any axioms" | sort | uniq -c

# omarchy, read-only (run directory ~/conway_kit/kne_cert_20261121)
sha256sum -c full_run_logs/FULL_RUN_SHA256SUMS.txt          # 18 OK
(cd provenance_20261122 && sha256sum -c SHA256SUMS.txt)     # 18 OK
sha256sum -c GENERATORS_SHA256SUMS.txt                      # 11 OK
grep TOTAL full_run_logs/engineB_stage1_full.log            # 16 lines; sum 19770 + 220125 + 19216
grep TOTAL indep_catB_run/engineB_catB_stage1.log           # same sums
tail -1 indep_catB_run/engineB_catB_stage2.log              # Stage 2 progress
cat engineA_catB_run/master.log                             # empty until Engine A starts
objdump -d indep_engine_B/libcd08_exact_13.so | cut -f3 | awk '{print $1}' \
  | grep -E '^v?(add|sub|mul|div|sqrt|cvt)[a-z0-9]*(sd|ss|pd|ps)$'   # no output
```

```bash
# Mac: recode catalog B and compare with omarchy's input (python3 -I)
#   per line: "<ci> <ci> 0 " + codes, with (Q,S) -> 0:(0,0) 1:(1,-) 2:(1,+) 3:(2,0)
#   expected sha256 c4a4303ebc10b3eaf6e1814c29792b6b863fd6ce5650f76e1f41555562ecb0aa, 259111 lines
```

Open item for the reader: the re-run commands of the engines themselves are
`run_full_kne_dual.sh` (run 1), `indep_catB_run/run_engineB_catB.sh` and
`engineA_catB_run/run_engineA_catB.sh` (run 2); none was started or modified for this note.
