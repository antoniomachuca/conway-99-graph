# Audit: universal K≠∅ dual run (omarchy ~/conway_kit/kne_cert_20261121), 2026-11-22

Status: **EXPLORED**. The run is complete and its logs are consistent. Criterion 3 is not met.

## Logs (checked on omarchy, read-only)
- Engine A: `COMPLETE range=[0,259111) processed=259111 sols=0 empty=23490 ... cap=0`.
- Engine B Stage 1, summed over 16 shard TOTAL lines: empty 19770 + farkas 220125 + surv 19216
  = 259111, unver 0. The survivors file has 19216 lines and no duplicate block ids.
- Engine B Stage 2: `blocks=19216 sols=0`, finished 08:02.
- SHA-256 manifest: every entry OK.
- "EXACT DUAL-ENGINE AGREEMENT ... DIFF=0" compares only the total solution counts (0 vs 0).
  Since both totals are 0, every block agrees on outcome. No other per-block quantity is compared.

## Farkas certificate (engineB_farkas.py, sha256 da1fb02a…)
- System A x = b, x ≥ 0, with every row an equality (row_lower = row_upper = b).
  The Farkas multiplier y is therefore sign-free.
- The `shift` adds a constant to the 30 partition rows (one per exterior orbit), so it raises every
  column dot by `shift`. Validity does not depend on it anyway: min_c(yᵀA) ≥ 0 and yᵀb < 0 are
  rechecked exactly afterwards (int64 bound ~354·4·1e13 < 9.2e18; rhs recomputed in Python int).
- The rows are the U-block (12 base orbits) of the quotient equations, with the 30 exterior orbits
  as unknowns (12 + 30 = 42, complete), plus the diagonal Q=1 / Q=2 counts and the line rows.
  Soundness assumes S = A(v,a) − A(v,ta), so Q=2 ⇒ S=0. This is consistent with the parity filter.
- Verdict: certificate sound **provided the option generation (U)/(S)/(Ue)/(So)/line/CD08 is sound**.

## Lean (Z2KNonEmptyReduction.lean, sha256 cdbf2f90…, identical on omarchy)
- Compiled here: `lake env lean`, rc 0, 14.7 s, 1.37 GB. 31 `#print axioms` lines, all ⊆
  [propext, Quot.sound] (15 [propext], 1 none). No sorry. Output in lean_out.txt.
- What it proves: Q01_R_zero, S1_D01 (A ⊔ B split), AB_line_count, no_internal_K_edge, row/cross
  sums, the b1 gauge lemma, and the (So) η-counts of 9 A-representatives (5 dead, 4 live).
- Z2CD08.lean (in repo): the PSD/rank contradiction lemmas for M_sS, M_rS, M_sQ, M_rQ are proved.
  The engines' 13×13 diagonals (12−G, 7−Mq, 12−G, 56−3Mq) match these matrices.

## Criterion 3 gaps (not proved anywhere)
1. WLOG relabelling of an arbitrary K-edge to lines (0,1), orbits o0, o1.
2. Completeness of the 9 (A, η) cases. Not proved: that every A(10) is equivalent to one of the
   listed representatives under S5 × 2^5 × (b0↔b1), and that the η choices reduce to the listed
   ones. Lean only evaluates (So) on the 9 given lists.
3. Catalog completeness and the canonical-form cut (259,111 blocks, Stab per case). Catalog B
   matches catalog A bijectively. Both, however, implement the same block definition: there is no
   generation from QuotientSystem.
4. The Stage 2 "second-line ordering" symmetry cut, and the B(4) same-line order.
5. Correctness of the exact PSD test inside cd08_exact_13 / Engine A (code review). Compare the
   r03 IvLDLN bug.
6. Derivation of the line rows (rq/rs) and of the (U)/(S) pair bounds from QuotientSystem.

## Criterion 2
- Both engines read the **same** r01_9cases (txt/json) and the **same** bk_a10_catalog.txt.
  Catalog B is only compared, never searched. The case/catalog spec is a shared input.
- Search code: separate files. Shared include/library not yet checked line by line.

## Criterion 4
- m=11 Gate 0 controls and fault injection pass (both engines). No positive control exists at the
  target. The rules in gaps 2–4 have no natural positive instance, so they need Lean (AGENTS.md §2).

## Update 12:30 — review of the other terminal's work (Gemini 4 Neon, term_32c82479)
- Six modules now sit in the main checkout (untracked): Z2KNonEmptyData, Z2KNonEmptyReduction,
  Z2CppBridge, Z2R02Reduction, Z2R03Reduction, Z2NoIsoTheory. `lake build` gives rc 0 for each.
  There is no Classical.choice and no sorry. The only warnings come from the existing
  SquareZeroTrace.lean.
- Closed: Gap 1 (`WLOG_K_edge_to_01`); A-mask coverage (`maskFrom_mem_walkA` +
  `allValidA_witness` + `actOrb_piOf_D01`); `stab_preserves_case`; Gap 6 (`QS_pointwise`,
  `pair_bounds_US`, `diag_counts_US`, `line_rows_and_pt_bound`, all derived from QuotientSystem).
  Gap 4 checked in code: the Stage 2 second-line and B(4) orderings only permute branches.
- **Still open — Gap 2 gluing.**
  - `eta_ok_{2,3,5,7}` are Bool `decide` checks on tables. No lemma links `checkEtaAllLoop` to
    QuotientSystem: nothing shows that the η of a real system satisfies `isSoValidMask`, or that a
    witness yields a relabelled system in case c.
  - `exists_canonical_case9` (∀ system with K≠∅ ∃ relabelling into one of the 9 cases) does not
    exist; Gemini says so itself.
- **Gauge.**
  - `b1_gauge_U22` gives an S′ with properties restricted to U22. It does not give
    QuotientSystem Q S′.
  - The engines filter S(o1, B_ord[0]) = +1. This is sound only if no constraint the engine checks
    involves the (o1, R) entries, where G(o1, x) may be ≠ 0. That looks plausible, because
    S(o1, R) = 0 and the LP rows are U×U, but it is not proved end to end.
- Status claims I do not accept:
  - r02 and r03 as "COMPUTATIONALLY VERIFIED". Z2R02Reduction and Z2R03Reduction prove rules only.
    They do not prove completeness of the 131,770 / 101,601-block catalogs. The r02 module
    docstring itself still says PENDING.
- Criterion 5: the generators of catalog B (indep_cat_B/step1_geom.py, step2_cases.py,
  step3_enum_catB.cpp) exist only on the Mac (Gemini brain dir). They are not in the omarchy
  manifest dir.
- The Engine B rerun on catalog B (catB_catalog.txt, catB_9cases.*) started 12:03 on omarchy,
  PID 293984.

## Update 13:35 — Z2KNonEmptyGlue.lean repaired (gap 2)
- Gemini's file (backup Z2KNonEmptyGlue.gemini_orig.lean) did **not** compile: 30 `error:` lines in Z2KNonEmptyGlue_chk.log (earlier "32" was a miscount). Its
  "zero sorry … PROVED" claim was false.
- Repaired by Claude (sha256 9cd89145b5ba4bc6…, copy Z2KNonEmptyGlue.repaired.lean): `lake env lean` rc 0,
  0 errors; `lake build Conway.Z2KNonEmptyGlue` rc 0. No sorry. All 24 `#print axioms` ⊆
  [propext, Quot.sound]; `exists_canonical_case9`: [propext, Quot.sound] → PROVED (choice-free).
- Choice sources removed: `by omega` for the Fin bound inside the theorem *statement*;
  `by omega` on conjunction goals (`22 ≤ a ∧ a < 42`); `simp only … at hle11; omega`;
  `Nat.lt_of_mul_lt_mul_left`, `Nat.pow_lt_pow_right`, `simp` in hfold_tb.
- Scope: every FlipConway X with K≠∅ is a relabelling into one of the 9 cases of
  `cases9Data`, which equal **catalog B's** catB_9cases.json (indep_cat_B/cases9.json).
  They are **not** the r01_9cases.json cases of the 08:02 dual run: those use other A
  representatives (canA_idx 2,3,5,7 with A_orbits [25,26,28,…], [24,26,…], [22,24,…], [23,25,…]).
  So the glue ties only to the catB Engine B rerun, not to Engine A / the first Engine B run.
- Still open for criterion 3: (a) the catalog of blocks per case is not generated in Lean from
  QuotientSystem; (b) the case-file convention (orbit numbering, η = Sg o0 o) vs the C++ input
  is not bridged (Z2CppBridge not audited); (c) the b1 gauge end to end.
- catB rerun at 13:34: Stage 1 unver=0, survivors=19216 (same count as run 1); Stage 2 at
  2600/19216, ETA ≈ 19:30.

## Update 14:00 — new Lean modules (Claude), rule inventory in RULES.md
- Conway/Z2KNonEmptyRules.lean (sha256 6f8bb06c…): `row_sum_B_Q`, `Q_two_B_Mq`, `mq_le_two`;
  PROVED (choice-free), axioms [propext, Quot.sound].
- Conway/Z2KNonEmptyStab.lean (sha256 a61afd2b…): the 46 Stab actions of the 9 catB cases are
  realised by `piOf p f f0 f0` (`stab_ok_c0..8`, kernel), and `stab_transform` shows that each
  maps a residual of the case to a residual of the same case, with the block transformed as in
  `canonicalize_and_stab`. The generator keeps the min key, so each stored key is realised; no
  group closure is needed. `stab_transform`, `stab_ok_c*`: [propext, Quot.sound]; `stabData_eq`:
  [propext]. Gap (c) closed.
- Gap (a): `Z2Quotient.Q_two_unique` (X-level) suffices, because the glue is X-level.
- Gap (d): r_max {15,15,20,20} = tr/c of MsS, MsQ, MrS, MrQ (Z2CD08 `tr_*`), the same in both
  engines; the coefficients equal αsS, αsQ, αrS, αrQ.
- cases9_input.txt (what step3 read) = cases9.json, and its geometry = the Lean export (byte check).
- Status remains **EXPLORED**: open items are listed at the end of RULES.md.
- Criterion 5 (partial): the catB generators, cases, geom, generator catalog/log and the Lean modules
  were copied to omarchy ~/conway_kit/kne_cert_20261121/provenance_20261122 (SHA256SUMS.txt,
  18 files; the generator hashes match the Mac copies). The run input catB_catalog.txt is an exact
  recoding of cat_B_bk_a10.txt (259111 lines; independent python check: codes 0/1/2/3 =
  (0,0)/(1,−)/(1,+)/(2,0), the same as encode_qs).
- Correction (from note 77): the repo's Z2KNonEmptyReduction.lean is now sha a6350a18… (1924 lines,
  66 axiom lines, extended by Gemini 12:30–12:58); the cdbf2f90… (611 lines, 32 axiom lines, not 31)
  cited above is the older copy at r01_attack/ and at the top of the omarchy run dir.
- Engine A smoke test on catB, 15:00: [0,50) processed=50 sols=0 cap=0; parser consumes all 5262
  tokens of catB_9cases.txt. Note 77 (docs/hz2_paths/77_kne_universal_cv_dossier.md) is the dossier.
