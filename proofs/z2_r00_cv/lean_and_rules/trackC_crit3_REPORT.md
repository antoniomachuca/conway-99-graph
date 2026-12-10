# Track C (Wave 7): Criterion 3 gaps for the Run 2 rules

Task: task_504668bbc3d7, dispatch ctx_9eae64ad0542. Date: 2026-12-05/06.

Target: `engine2_d1_v5b --msS-exact-sq --hasse-w15-full --no-w15-corank2`. Source:
`scratch/r00_wave6_20261205/omarchy_deploy/engine2_d1_v5b.cpp`. Input:
`scratch/r00_wave7_20261205/trackB_crit3/REPORT.md`.

## Summary

- **New Lean modules.** Five, all compiled cleanly: rc=0, 0 warnings, 0 errors, no `sorryAx`, no
  project axioms. Every theorem has a `#print axioms` line.
- **Written proofs.** `PROOFS.md` §1–§9 gives, for every item, the statement, proof, code correspondence
  (v5b function and lines) and a status label.
- **Status of the run.** Nothing here excludes a `QuotientSystem`. r00 and hZ2 stay PENDING. The Run 2
  search stays EXPLORED. Criterion 3 is now covered as follows: Lean for the mathematics of every
  item, written proofs for the code correspondence, and one open sub-item (hch (E), below).
- **Scope.** No existing `.lean` file was edited. No `lake build` was run. No commits were made.
  omarchy, `kanvas.json` and `trackA_e1_v3/` were not touched. `FC99Bridge.lean` was already modified
  before this task (git status at start) and was left alone.

## Items 1–9

| # | Item | Method | Lean (module: theorems) | Status |
|---|------|--------|-------------------------|--------|
| 1 | A3 at quotient level | Lean + code reading | `Conway/R00CVQuotient.lean`: `a3_half`, `a3_quot` | PROVED (choice-free), [propext, Quot.sound]. Code correspondence: auditable proof (§1). |
| 2 | Odd Q=1 cycle on a completed line | Lean + code reading | `R00CVQuotient`: `g_pm_E`, `line_step`, `line_cycle_even`, `no_odd_line_cycle` ([propext, Quot.sound]); `pm_mul3` (no axioms) | PROVED (choice-free). Walk ↔ periodic sequence, wrap-around included: auditable proof (§2). |
| 3 | Rank-11 R13 border identity, plus rank 12/13/≥14 border rejections | Lean + code reading | `R00CVArith`: `det_border`, `det_border1`, `det_border2_isotropic`, `neg_sq_mul_qr_nonsquare`, `schur00_zero_of_det1_zero`. `R00CVSchurBridge`: `border_blocks`, `det_bordM`, `no_nonsingular_principal`, `r11_border_reject`, `kernel_reject`, `r12_border_reject_nonsq`, `r13_schur_nonzero_reject`, `r13_parent_nonsq_reject` | PROVED (classical), [propext, Classical.choice, Quot.sound]. RREF kernel vector = Schur entry: auditable proof (§3). |
| 4 | Schur normalisation for Leg49, Rank2_49 and Val7_Odd (det·M − cᵀ adj c vs code `codeSchur`, mod 49/343) | Lean + code reading | `R00CVArith`: `adjugate_congr`, `schur_congr`, `dvd_pow_iff_of_congr`, `qr_scale_zmod7`, `det3_scale`, `prime_seven_int`, `coprime_pow_seven` (classical); `div7_congr`, `minor2_scale` ([propext, Quot.sound]). `R00CVSchurBridge`: `det_map_cast`, `not_dvd_of_det_ne`, `cast_eq_of_dvd_sub`, `mod7_class`, `schurEntry_congr`, `schurEntry12_congr`, `div7_cast`, `code_r13_entry`, `code_leg49_r13`, `code_rank2_49_r13`, `code_val7_diag_r13`, `code_val7_pair_r13`, `code_r12_entry`, `code_leg49_r12`, `code_rank2_49_r12` | PROVED (classical), except `div7_congr` and `minor2_scale`, which are PROVED (choice-free). Code arrays = `codeSchur` and the rank logic of `rank2_49_fast_ok`: auditable proof (§4). |
| 5 | Hensel inversion 7→49→343; right inverse two-sided | Lean + code reading | `R00CVArith`: `newton_ring` ([propext], choice-free); `newton_step_reduced`, `right_inv_of_left_inv_mod` (classical) | PROVED. Gauss–Jordan = left inverse, and the intermediate reductions are `k•F` terms: auditable proof (§5). |
| 6 | Bareiss decision ⇒ CD08 certificate; corank-0 square; M_sS exact square; two-row Sylvester on the mate path | Lean (certificate identities) + written proof | `ConwayLattice/ConwayLattice/R00CVCert.lean`: `bord_mulVec`, `quad_bord`, `quad_border_adj`, `quad_border_adj_neg`, `quad_border_ker`, `quad_border_ker_neg`. Existing: `Z2CD08.no_sys_of_psd_*`/`no_sys_of_rank_*`, `Corank0SqBridge.border1_det`/`corank0_sq_M_*`/`prime_to_lam_part_is_sq`/`sylvester_border2_submatrix`, `MsSExactSquare.msS_minor_isSquare` | New identities PROVED (classical). Rejection ⇒ certificate: auditable proof (§6). |
| 7 | W15 call sites (which minors, leading-minor chain of a pivot, fewer primes only weaken) | Written proof | Uses `pivot15_leadingMinors_hasse` and `pivot14_leadingMinors_hasse` (PROVED, classical) | Auditable proof (§7), not PROVED. |
| 8 | Mate Sylvester filter (row 25) and carry-mate path (row 16) lose no completion | Written proof | Uses `pair_bounds_US`, `two_unique`, `hier_consequences_of_min`, `sylvester_border2_submatrix`, `Z2R00CombCuts` L3/L4 | Auditable proof (§8), not PROVED. |
| 9 | hcov for `reduce_by` with M0/M1; hch for the composite generator | Lean model + written proof | `Conway/R00CVReduce.lean`: `dedupKeep_sub`, `presI_inv`, `reduceRows_sub`, `presI_of_inStab` ([propext]); `dedupKeep_cover_aux`, `dedupKeep_cover`, `bestOf_mem`, `reduceBy_cover`, `codeKey_eq_pointwise`, `keyEq_of_codeKey`, `codeKey_congr`, `hcov_of_reduceBy` ([propext, Quot.sound]); `bestAux_mem` ([Quot.sound]); `bestOf_isSome` (no axioms) | hcov model PROVED (choice-free); code ↔ model and the `hM` inputs: auditable proof. hch: reduction to (E)+(F) is an auditable proof; **(E) open**. |

## Lean modules (axiom sets from the logs)

| Module | Theorems | Axiom sets | Final SUMMARY line |
|--------|----------|------------|--------------------|
| `Conway/R00CVQuotient.lean` | 7 | 6 × [propext, Quot.sound]; `pm_mul3`: none | `SUMMARY R00CVQuotient: rc=0 warnings=0 errors=0 sorryAx=0 axiom_lines=6 classical=0 nonstd=0 no_axioms=1` |
| `Conway/R00CVReduce.lean` | 14 | [propext] ×4, [propext, Quot.sound] ×8, [Quot.sound] ×1, none ×1 | `SUMMARY R00CVReduce: rc=0 warnings=0 errors=0 sorryAx=0 axiom_lines=13 classical=0 nonstd=0 no_axioms=1` (`axiom_lines` counts only "depends on axioms" lines: 13 + 1 axiom-free = 14) |
| `ConwayLattice/ConwayLattice/R00CVArith.lean` (Mathlib only) | 17 | `newton_ring` [propext]; `div7_congr`, `minor2_scale` [propext, Quot.sound]; 14 × [propext, Classical.choice, Quot.sound] | `SUMMARY R00CVArith: rc=0 warnings=0 errors=0 sorryAx=0 axiom_lines=17 classical=14 nonstd=0` |
| `ConwayLattice/ConwayLattice/R00CVSchurBridge.lean` (imports R13Downstream, R00CVArith) | 23 | 23 × [propext, Classical.choice, Quot.sound] | `SUMMARY R00CVSchurBridge: rc=0 warnings=0 errors=0 sorryAx=0 axiom_lines=23 classical=23 nonstd=0` |
| `ConwayLattice/ConwayLattice/R00CVCert.lean` (Mathlib only) | 6 | 6 × [propext, Classical.choice, Quot.sound] | `SUMMARY R00CVCert: rc=0 warnings=0 errors=0 sorryAx=0 axiom_lines=6 classical=6 nonstd=0` |

- **Earlier runs in the logs.** Each log keeps every compile run of its module. The earlier runs failed
  (`rc=1`, `sorryAx` from elaboration errors) and were fixed. Only the last SUMMARY line of each log
  applies to the file on disk; every file's mtime is earlier than its last log entry.
- **How each module was compiled.** One file at a time, at nice 10:
  - `Conway/` modules: `lake env lean` through `lean_one_conway.sh`.
  - ConwayLattice modules: `scratch/r00_wave6_20261205/lean_one.sh`. `R00CVSchurBridge` ran at
    `-M4096`.
- **Build side effects (two `.olean` files emitted).** No `lake build`; neither source file was edited.
  - `.lake/build/lib/lean/ConwayLattice/R00CVArith.olean`, written with `lake env lean -o … -i …`
    (rc=0, in `logs/lean_R00CVArith.log`). It was needed as an import of R00CVSchurBridge.
  - `.lake/build/lib/lean/Conway/Z2R00CombCuts.olean`, from the unedited existing module, written with
    `lake env lean -M3072 -j1 -o … -i …`. The olean was absent. Result: rc=0, 123 axiom lines, 0
    `Classical.choice`, 0 `sorryAx` (`logs/olean_Z2R00CombCuts.log`).

## Open items

1. **hch (E): completeness of `enumerate_rows_r4`** (v5b 5020–5440). I did not audit it line by line.
   hch needs it, and with it the item-9 conclusion for `d01_chain`. Track B rows 1–3, 14 and 15 cover
   parts of it. Open until a line-by-line audit or a Lean model of the enumerator exists.
2. **Code ↔ `Z2CD08.quad` indexing.** `R00CVCert` states the certificates as `v ⬝ᵥ (bord *ᵥ v)` on
   `Fin r ⊕ Fin 1`. `no_sys_of_psd_*` expects `quad` as a `sumI` over an index list `I : Fin m → Fin 42`.
   The step from one to the other (reindexing a finite sum) is written, not formalised.
3. **Bareiss invariants not formalised.** The current pivot entry is the leading-minor ratio, skipped
   indices have zero rows, `ker_f`/`ker_P` is an exact kernel vector, and `adj128` is the adjugate.
   Items 6 and 7 depend on these; they are a written argument (§6, §7).
4. **C++ Hilbert symbols as Serre's formula.** `hil2_*`, `hil7_*` and `hil_p_mpz` were checked by
   reading the code, not formally (§7).
5. **Code-array identifications.** For items 3 and 4: `f.inv`, `X1`, `X2`, `W343`, `S343`, `SF`,
   `s_xf`, `s_xx` = `codeSchur` and its inverses, and the rank logic inside `rank2_49_fast_ok`. These
   are written, not formalised.
6. **Mate-pair constants.** `Mq(x, mx) = 2` and `G(x, mx) = 0`, used in item 8 for (U)/(S) at a mate
   pair, are taken from the geometry tables. They are not re-derived here.
7. **The rank-11 `det7 == 0` fallback and the i128/GMP dual paths** are outside this item. Track B
   rows 17 and 21 cover them by `r13_border_ref`/`--verify-r13` replay and the `proj_match` self-tests.
8. **Items 7 and 8 have no Lean composition.** Each ingredient is a Lean theorem, but the
   composition itself is a written proof.

## Files

- `PROOFS.md`: written proofs §1–§9 (updated in C2 with §6 Bareiss invariants and §9(E) `enumerate_rows_r4` completeness).
- `REPORT.md`: this file.
- `hchE/`: `bf.hpp`, `harness.cpp`, `harness`, `run.sh`.
- `logs/lean_R00CV{Quotient,Reduce,Arith,SchurBridge,Cert,QuadIndex}.log`, `logs/olean_Z2R00CombCuts.log`,
  `logs/olean_R00CVCert.log`, `logs/final_lean_audit.log`, and `logs/hchE_*`.
- `lean_one_conway.sh`.
- `sha256_manifest.txt`: covers all of the above and the six verified `R00CV*` Lean modules.

---

## Track C2 Closure (2026-12-06): `hch` (E), `R00CVQuadIndex.lean`, and Six-Module Verification

### 1. `hch` (E): Completeness of `enumerate_rows_r4`

- **Written proof:** Added in `PROOFS.md` §9(E) (auditable proof, not formalized in Lean).
- **Empirical differential check (`hchE/`, status: EXPLORED):** `hchE/run.sh` compiled unchanged
  `engine2_d1_v5b.cpp` (`82d28914…1f49`) with `-DENGINE2_V5_NO_MAIN` against independent brute-force
  `hchE/bf.hpp` across 6 blocks covering all 3 strata (`0000`, `0952`, `1236`, `1678`, `2484`, `2775`)
  plus 1 fault-injected negative control (`--weaken-l3` on `b_0000`). All 7 runs exited `rc=0`
  (`logs/hchE_run.status` ends `DONE`):

| run | states | pairs | eng_rows | bf_rows | bf_leaves | miss | miss_survive | eng_dups | geo_bad |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `b_0000` | 76 | 2,136 | 2,990,849 | 1,146,955 | 24,160,339 | 0 | 0 | 0 | 0 |
| `b_0952` | 76 | 2,136 | 3,615,735 | 1,414,068 | 24,244,562 | 0 | 0 | 0 | 0 |
| `b_1236` | 76 | 2,136 | 3,281,413 | 1,295,810 | 25,007,834 | 0 | 0 | 0 | 0 |
| `b_1678` | 76 | 2,136 | 3,050,086 | 1,317,541 | 24,622,888 | 0 | 0 | 0 | 0 |
| `b_2484` | 76 | 2,136 | 3,172,678 | 1,391,510 | 24,302,113 | 0 | 0 | 0 | 0 |
| `b_2775` | 76 | 2,136 | 3,700,726 | 1,686,052 | 24,656,657 | 0 | 0 | 0 | 0 |
| **Total (6 blocks)** | **456** | **12,816** | **19,811,487** | **8,251,936** | **146,994,393** | **0** | **0** | **0** | **0** |
| control `--weaken-l3` (`b_0000`) | 4 | 117 | 215,139 | 245,313 | 1,844,343 | **103,503** | 0 | 0 | 0 |

All extra rows emitted by `enumerate_rows_r4` over brute force (`extra_by_reason[dom,hier,line,pair,r13]`)
are `r13` only (`0,0,0,0,*`), as expected because `enumerate_rows_r4` emits rows before full `r13_border_fast`.

### 2. Sixth Lean Module: `ConwayLattice/ConwayLattice/R00CVQuadIndex.lean`

Closes Open Item 2 above (`Code ↔ Z2CD08.quad indexing`) in Lean: formalizes `sumI_eq_sum`,
`quad_eq_dot`, `quad_eq_bord`, `exists_quad_neg_of_dx`, `exists_quad_neg_of_ker`, `adj_cert`, `adj_symm`,
and the 12 `QuotientSystem` bridges (`no_sys_of_{dx,ker,det}_{sS,rS,sQ,rQ}`). Two unused `Matrix.one_apply`
simp arguments on lines 122–123 were removed during final audit so the module compiles with 0 warnings.
Open Item 3 (Bareiss invariants) is closed as a written proof in `PROOFS.md` §6.

### 3. Final Six-Module Sequential `lake build` + `lake env lean` Audit (`logs/final_lean_audit.log`)

All 6 modules built one target at a time at `nice -n 10` (`lake build <Target>`, then `lake env lean`
at `-M3072 -j1` for `Conway/*` and `-M4096 -j1` for `ConwayLattice/*`), all `rc=0`:

| Module | Theorems | Warnings / Errors / `sorryAx` / Non-std | Axiom Sets & Taxonomy |
|---|---:|---|---|
| `Conway/R00CVQuotient.lean` | 7 | `0 / 0 / 0 / 0` | **PROVED (choice-free)**: 6 × `[propext, Quot.sound]`, 1 × none |
| `Conway/R00CVReduce.lean` | 14 | `0 / 0 / 0 / 0` | **PROVED (choice-free)**: 4 × `[propext]`, 8 × `[propext, Quot.sound]`, 1 × `[Quot.sound]`, 1 × none |
| `ConwayLattice/ConwayLattice/R00CVArith.lean` | 17 | `0 / 0 / 0 / 0` | 3 **PROVED (choice-free)** (1 × `[propext]`, 2 × `[propext, Quot.sound]`); 14 **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`) |
| `ConwayLattice/ConwayLattice/R00CVCert.lean` | 6 | `0 / 0 / 0 / 0` | 6 **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`) |
| `ConwayLattice/ConwayLattice/R00CVQuadIndex.lean` | 19 | `0 / 0 / 0 / 0` | 19 **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`) |
| `ConwayLattice/ConwayLattice/R00CVSchurBridge.lean` | 23 | `0 / 0 / 0 / 0` | 23 **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`) |
| **Total** | **86** | **`0 / 0 / 0 / 0`** | **24 PROVED (choice-free) + 62 PROVED (classical)** |

`ConwayLattice/ConwayLattice/FC99Bridge.lean` was not touched. `r00`, `hZ2`, and `3K_2` remain **PENDING**.

