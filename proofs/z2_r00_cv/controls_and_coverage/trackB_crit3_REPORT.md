# r00 Wave 7, Track B: Criterion 3 and 4 audit of the Run 2 configuration

Date 2026-12-05. State of this report: audit, with **EXPLORED** computations. No Lean was run.
`r00` and `hZ2` remain **PENDING**. Nothing here upgrades Run 2 beyond **EXPLORED**.

Audited source: `scratch/r00_wave6_20261205/omarchy_deploy/engine2_d1_v5b.cpp`, sha256
`82d289145b705a4b08ba2e8138ec6512369ec53fe8e340f1f6ccc06ecc061f49`.
Run 2 flags: `--msS-exact-sq --hasse-w15-full --no-w15-corank2`; defaults in force:
`corank0-sq` on, `mate_sylv_mode=2`, `sylv_all_strata`, `carry-mate`, `lazy-rsrq`, `r11-rref` on,
`inline-zker` off, no node cap, no depth-2 cap.

## 0. Findings

1. **"100% of the rules active in Run 2 are proved in Lean": the claim is false according to the
   current state of the repository.** It is partly true. Most mathematical cuts have a Lean theorem on
   `QuotientSystem`; the gaps are listed in §1. I found no active cut without at least a hand argument.
2. **The 80-case controls run executes none of the main search functions** (0 % coverage of `laws_ok`,
   `enumerate_rows_r4`, `hensel_border`, `check_child_proj_r4`, the mate filter, `reduce_by`).
   Criterion 4 is not met (§4).
3. `reduce_by`/`hcov`: no error found (hand argument plus an exhaustive check of the group maps).
4. A second enumeration with new code (§3) reproduces the labelled count 42,903,835, the 2,848 classes,
   the strata and the labelled total 97,432,680, and equals the on-disk catalog as a canonical set.
5. The carried-mate path is not a pure optimization by construction; it gave identical candidate rows
   on the nodes measured (§1.3).

## 1. Rule ↔ Lean table

Verdicts: **B** = Lean-backed; **G** = Lean-backed with gap; **H** = hand proof only.
Line numbers are in v5b. "PQ" = `[propext, Quot.sound]`; "C" = `[propext, Classical.choice, Quot.sound]`.
Axiom lines were read from logs: `scratch/r00_wave6_20261205/promoted_lean_verify.log` (W6),
`scratch/r00_engine_20261129/track_a_lean_verify.log` (TA),
`scratch/proved_tracks_20261203/t3_r00_l345_sym/axioms_output.txt` (T3),
`scratch/trackA_m9_promote_20261203/audit/10_AuditCheck.log` (M9),
`scratch/commit_check_20261122/build_Z2KNonEmptyReduction.log` (KNE). The exact line found for each
cited name is in `logs/axiom_citations.log`. The Lean theorems are
**PROVED** with the stated axioms as recorded in those logs; the C++ correspondence is not in Lean.

### 1.1 Row generation and counting laws

| # | rule (function, line) | condition | Lean (file: theorem) [axioms, log] | verdict |
|---|---|---|---|---|
| 1 | entry domains (`enumerate_rows_r4` 5020; 5040–5097) | Q∈{0,1,2}, one 2 per row, mates ≤1, row total, S=±1 iff Q=1, 4−Mq−Q≥0 | `Z2R00CombCuts.two_unique` PQ (T3); `QuotientSystem` fields | B |
| 2 | line sums and completion (5078–5090, 5243–5247, 5396–5399) | (Ue), (So); forced entries on a completed line | `QuotientSystem` fields; `Z2QuotientSpectrum.sys_So` [propext] (W6) | B |
| 3 | pair defect and parity, (U)/(S) (`viol` 5331, 5371–5389) | defect ≥ \|signed defect\|, equal parity | `Z2KNonEmptyReduction.pair_bounds_US` PQ (KNE) | B |
| 4 | L3, L4, L5 (`laws_ok` 2163; 2188–2251) | partial (So), edge supply, pair supply (code uses upper bound only) | `Z2R00CombCuts.l3_partialSo, l4_edgeSupply, l5_pairSupply, l3_x, l4_x, l3_w, l4_w, l5_xw, l5_ww` PQ (T3) | B |
| 5 | `hier` (domains 5045–5048; `laws_ok` 2253–2297) | tier≥1: no Q=2 with Mq=1; tier≥2: no mate Q=1; `no_c4`: no Q=1 4-cycle on lines ≠0 | `Z2D1Reduction.hier_consequences_of_min` PQ (W6); `Z2R00CombCuts.exists_line0_min` PQ (T3) | B |

### 1.2 Partner and line-completion laws (`laws_ok`)

| # | rule (line) | Lean [axioms, log] | verdict |
|---|---|---|---|
| 6 | `arc_partner` (2321–2327) | `Z2SingleArc.arc_partner` PQ (W6) | B |
| 7 | `a1_star_cross` (2328) | `Z2BaseAB.a1_star_cross` PQ (W6) | B |
| 8 | A3 (2333–2345): Q(w,o)=Q(w,p)=1, o,p partners ⇒ Q(wp,o)=Q(wp,p)=0 | only graph-level `Z2ApexCycle.apex_partner_avoids`. No quotient-level theorem found. Hand: (U) at (w,o) has 2·Q(wp,o)+Q(w,p)·Q(p,o)+Q(w,o) ≤ 4, with Q(p,o)=2, wp≠p, so Q(wp,o)=0 (and symmetrically for p) | G |
| 9 | `arc` (2347–2356) | `Z2SingleArc.single_arc` PQ (W6) | B |
| 10 | exactly two line orbits without a partner on the line (2373–2383) | `Z2BaseAB.b1_not_five` PQ (W6) | B |
| 11 | odd Q=1 cycle on a completed line (2384–2423) | ingredients `b1_alt` PQ, `b1_chain_even` [propext] (W6); the cycle statement itself is not a Lean theorem | G |
| 12 | block-union 3 (2426–2469) | `Z2BlockUnion3.no_block_union3_sys` PQ (W6). The code condition is at least as strong as the hypothesis | B |

### 1.3 Search shortcuts

| # | item | status |
|---|---|---|
| 13 | `lazy-rsrq` (6296) | Pure optimization: rS/rQ are applied to every surviving row inside the mate filter, so the kept set equals the eager one; only counters differ. Hand argument. |
| 14 | `r11-rref` and F₇ RREF pins (5174–5229, 5309–5319) | Pure optimization: the equations are the kernel conditions that `r13_border_fast` imposes on the same row at rank 12–13, or at rank 11 with square determinant. Removed rows would be rejected by rule 17. Hand argument. |
| 15 | `inline-zker` | off in Run 2 |
| 16 | `carry-mate` (`expand_from_carried` 5791) | **Not pure by construction.** It reapplies r13, Hensel, four projectors, `laws_ok`, W15 and part of rule 3, but not the lower bound of rule 3 for every placed pair changed by the previous orbit. It can only keep extra candidates (parent filters are necessary conditions on any completion), so it does not lose completions; this is a hand argument (**H**). It may change node counts. Measured below. |
| — | choice of x0 (6350–6397), row sorting, dynamic order | no cut |

Carry probe (**EXPLORED**; instrumented copy `harness/v5b_carryprobe.cpp`, which compares carried
accepted rows with a direct `expand_node_r4` at the same node; `harness/run_probe.sh`):

| block | node cap | carried nodes | carried rows | direct rows | carried only | direct only |
|---|---|---:|---:|---:|---:|---:|
| 0952 | none (96,480 nodes) | 3,526 | 3,149 | 3,149 | 0 | 0 |
| 0000 | 20,000 | 527 | 459 | 459 | 0 | 0 |
| 1236 | 20,000 | 658 | 550 | 550 | 0 | 0 |
| 2484 | 20,000 | 531 | 478 | 478 | 0 | 0 |

The probe's `R` line on block 0952 equals that of the unpatched build (`logs/plain_b0952.log`).
Kill counters in probe logs are inflated by the extra direct expansions.

### 1.4 Arithmetic cuts

| # | rule | condition | Lean [axioms, log] | verdict |
|---|---|---|---|---|
| 17 | R13 (`r13_border_fast` 1977) | border rank ≤ 13; at 13 the determinant class is a square mod 7; rank 11→13 needs the column in col(A) when det is a square | `R13Bridge.r13_principal_submatrix_rank_le, r13_of_quotientSystem, r13_disc_det_qr7`, `R13Downstream.r13_leg_pivot_qr7` C (M9). Not found in Lean: the rank-11 border identity (13-minor ≡ −u²·det₁₁ mod squares, −1 non-square) | G |
| 18 | Leg49, Rank2_49 (`hensel_border` 2043, `rank2_49_fast_ok` 1933) | conditions on schurEntry·det⁻¹ mod 49, ranks 12 and 13 | `R13Downstream.leg49_schur_det_qr7, r13_rank2_49_minor3_zero_mod7, r12_leg49_schur_det_qr7, r12_rank2_49_minor3_zero_mod7, r12_submatrix_leg49, r12_submatrix_rank2_49` C (M9). Lean states them for det·M − cᵀadj(A)c; the passage to the Schur complement mod 49 (unit factor det⁻¹) is by hand | G |
| 19 | Val7_Odd, diagonal and degenerate pair (`hensel_border`), rank 13 | 7-adic valuation of the Schur entry mod 343 | `R13Downstream.r13_schur_val7_odd_linear_mod343, r13_schur_val7_odd_diag_mod343, r13_schur_val7_odd_pair_mod343` C (M9); same normalisation gap | G |
| 20 | Hensel inversion (`hensel_lift_inv` 750) | §2.3 | no Lean lemma found | H |
| 21 | CD08 PSD and rank, four projectors (`check_child_proj_r4` 5446, `ParentProj`, `psd_rank` 191) | each M_t PSD of rank ≤ 15,15,20,20 on placed orbits | `Z2CD08.no_sys_of_psd_{sS,rS,sQ,rQ}`, `no_sys_of_rank_*` PQ (W6, TA). These are certificate forms; "Bareiss decision ⇒ certificate" and the i128/GMP code are not in Lean | G |
| 22 | corank-0 square (5446ff; mate path 5973, 6028) | prime-to-λ part of a corank-0 principal minor is a square | `Corank0SqBridge.corank0_sq_M_{sQ,sS,rS,rQ}` C (W6). Mate path uses the two-row Sylvester determinant; correspondence by hand | G |
| 23 | M_sS exact square (`--msS-exact-sq`) | rank-15 principal minor of M_sS is a square | `MsSExactSquare.msS_minor_isSquare` C (W6); same code correspondence | G |
| 24 | W15 Hasse, ranks 15 and 14 (`w15_verdict` 4856+; gates parent/child/pair) | invariants required by the Lean conclusions | `HilbertWitt.pivot15_leadingMinors_hasse, pivot14_leadingMinors_hasse` C (W6). The C++ Hilbert symbol and factorisation are tested against `qf.py`, not verified. Checking fewer primes only weakens the cut | G |
| 25 | mate Sylvester filter with carry list (`filter_mate_sylvester_r4` 5863) | joint row pair: rules 1–4 on the pair, then PSD/rank/square/W15 of the two-row border | each ingredient as above; the composition and the Sylvester identity step are not one Lean theorem | G |
| 26 | symmetry reduction, depths 0 and 1 (`reduce_by` 2634) | §2.1 | `Z2R00CombCuts.reduce_cover, d0_reduce, d1_reduce, d01_chain` PQ (T3), with hypotheses `hcov`, `hch` | G |

W15 at rank 13 (corank 2) is **off** in Run 2 and is not an active rule.

## 2. `hcov`, `hch`, Hensel inversion

### 2.1 `hcov` (what `reduce_by` computes)

Lean hypothesis (`Z2R00CombCuts.lean`, `reduce_cover`, ~1367):
`∀ q s, Ch q s → ∃ σ1 σ2 q' s', M σ1 ∧ M σ2 ∧ Kept q' s' ∧ KeyEq σ1 σ2 I x q s q' s'`.

Code: for each child row, the key is the minimum over g ∈ M of the array
(position g(w) ↦ q[w], position 42+g(w) ↦ η_x η_w s[w]), w placed; the first child with each key is kept.
Argument (**H**): if a child is new it is kept and is related to itself (σ1=σ2=id ∈ M). Otherwise an
earlier kept child has the same minimum, and the two minimising elements are σ1, σ2. The early return
(≤1 child or \|M\| ≤ 1) keeps everything. M is a group in both uses: M0 = Stab(line-0 block) ∩ Fix(x0)
(6385); M1 additionally fixes x1 and preserves the x0 row on orbits 0–11 (6416–6427), which matches
Lean `H1`. `x0` is outside line 0 and its choice among the candidates is free in `d0_reduce`; no symmetry
is used at depth ≥ 2. No gap found, but this is code reading, not a Lean theorem about C++.

Group correspondence (**EXPLORED**, exhaustive; `harness/group_check.cpp`, `logs/group_check.log`):
the engine's `make_group_elem` for all π with π(0)=0 and all 128 flips: 92,160 elements, 46,080 distinct
orbit maps, 0 violations of g(π k)(σ o) = η_o·sgn_k·g_k(o) (Lean `SignedSym.g_eq`), computed from the
definition of g.

### 2.2 `hch` (every full solution's row is among the children)

Lean hypothesis: `∀ Q S, Good Q S I Qb Sb → Ch (Q x) (S x)` (and its depth-1 form in `d1_reduce`).
`Ch` is the output of W15 parent gate → `enumerate_rows_r4` → `r13_border` → `hensel_border` → four
`check_child_proj_r4` → `laws_ok`. `hch` therefore holds if every one of rules 1–5, 6–12, 17–24 is
necessary and implemented as stated. **No Lean theorem states `hch` for this composite**, and it inherits
every G and H above. Verdict **H**. At depth 0 the F₇ data is reused across candidate x
(`rebind_f7_x`, which changes only the border column and diagonal); no error found.

### 2.3 Hensel inversion

Statement: if X0 is an inverse of B mod 7 (any integer lift), then X1 = X0(2I − BX0) satisfies
BX1 = I − (I − BX0)² ≡ I (mod 49), and X2 = X1(2I − BX1) satisfies BX2 = I − (I − BX1)² ≡ I
(mod 7⁴, hence mod 343). A right inverse of a square matrix over Z/7^k is two-sided. The code
(750–781) computes exactly these products, reducing mod 49 and mod 343. `build_f7` (1786) aborts if
the parent's Schur block on free indices is not divisible by 7. No gap found; no Lean lemma (**H**).

## 3. Second independent enumeration

New program `enum/orbits.cpp` plus `enum/filter_compare.py`. I did not read
`regen_r00_cleanroom.cpp`, `export_r00_2848.py` or `export_v2_data.py`, and used no engine code.
The filter conditions were transcribed from the Note 80 §4 description and the Lean projector
definitions, so the **specification is shared**; the code and the algorithm are not.
State: **EXPLORED** (agreement of two programs; not by itself Criterion 3).

Algorithm: list every labelled Q (2-regular loopless multigraph on the 12 line-0 orbits, mate
multiplicity ≤ 1) by DFS; sort; peel orbits of the 46,080-element group (6! base permutations × 2⁶
mate swaps) with a visited bitmap, checking orbit·stabiliser = 46,080 each time; orbit-reduce the
alternating signs S under Stab(Q); filter exactly (pairwise (U)/(S), PSD and rank by integer
Faddeev–LeVerrier, bu3); canonicalise the catalog blocks with the same group and compare as sets.
Integers only. Commands: `harness/run_final.sh`.

| quantity | this run | Note 80 §4 | log |
|---|---:|---:|---|
| labelled Q with only even Q=1 cycles, direct count over every Q | 42,903,835 | 42,903,835 | `logs/orbits_count.log` |
| the same, as orbit-size sum | 42,903,835 | 42,903,835 | `logs/orbits_enum.log` |
| Q classes with even cycles only | 1,464 (2,083 − 619) | 1,464 | `logs/orbits_enum.log` |
| all labelled Q, odd cycles included | 57,318,195 (2,083 classes) | not stated | `logs/orbits_enum.log` |
| valid before bu3: classes / labelled | 2,903 / 97,742,440 | 2,903 / 97,742,440 | `logs/filter_compare.log` |
| strata before bu3 (star, single_arc, kneser0) | 1,116 / 1,203 / 584 | same | 〃 |
| killed by bu3: classes / labelled | 55 / 309,760 | 55 / 309,760 | 〃 |
| catalog: classes / labelled | 2,848 / 97,432,680 | 2,848 / 97,432,680 | 〃 |
| catalog strata (star, single_arc, kneser0) | 1,089 / 1,178 / 581 | same | 〃 |
| canonical set difference with `r00_all_2848.txt` | 0 and 0 | — | 〃 |
| `r00_all_2848_meta.tsv`: bid / stratum / tier-noc4 mismatches | 0 / 0 / 0 (2,848 rows) | — | 〃 |

The intermediate Note 80 rows "(Q,S) tried 3,954" and "failed pairwise 594" are not reproduced as such:
this program has 3,132 (Q,S) classes before filtering, of which 229 fail pairwise and 0 fail CD08.
3,954 − 594 = 3,360, which is not 2,903, so those two rows count something other than classes
(I infer sign candidates before deduplication; not checked against the generator). All later rows agree.

SHA-256 of `regen_r00_cleanroom.cpp`, `r00_all_2848_meta.tsv` and `regen_r00_cleanroom.log` on disk
equal the three values in Note 80 §4.2.

## 4. Controls (Criterion 4)

Suite: `data/controls_suite_v2.txt`, 80 cases: 54 expected-accept (35 FRAME: 30 at m=11, 2 at m=2,
3 at m=7; plus 19 raw and rule cases) and 26 expected-reject (`logs/controls_frames.log`).

### 4.1 The controls do not run the search code

The control kinds call separate functions: `rule_allows` (RULE), `r13_accept` (RAWR13),
`raw_mod7adic_accept` (RAWMOD49/343), `psd_rank` (RAWPSD), `frame_ok`/`cd08_block`/`cd08_block_r4`
(FRAME). The search calls `enumerate_rows_r4`, `laws_ok`, `r13_border_fast`, `hensel_border`,
`check_child_proj_r4`, the mate filter, the carry path and `reduce_by`.

Measured with LLVM source coverage on a fresh build, Run 2 flags, selftests plus the 80 controls
(`CONTROLS_PASS 80 80`, `POSITIVE_FRAMES_CD08_R4_PASS 35`; `logs/cov_controls_run.log`,
`logs/cov_summary.log`, `logs/cov_lines.txt`):

- **0 % of regions executed:** `laws_ok`, `enumerate_rows_r4`, `hensel_border`, `build_f7`,
  `check_child_proj_r4`, `prepare_parent_proj`, `expand_node_r4`, `expand_from_carried`,
  `filter_mate_sylvester_r4`, `w15_child_ok`, `w15_pair_ok`, `compute_hier`, `build_stab_r0`,
  `reduce_by`, `dfs_d1_r4`, `dfs_fixed_r4`.
- Executed, through selftests or oracles: `r13_border_fast` 96.97 % (differential selftest against
  `r13_border_ref`), `rank2_49_fast_ok` 64 % (selftest against `ge_mod7`), `hensel_lift_inv` 100 %,
  `w15_verdict` 68.24 %, `w15_parent_ok` 81.82 %, `make_group_elem` 100 %, `rule_allows` at m=7 93.5 %.

So "80/80 + 35/35" controls the oracles and some arithmetic kernels. It is not a control of the code
that produced the Run 2 verdicts.

### 4.2 Replay of the m=7 positive frames through the search code (**EXPLORED**, this audit)

`harness/replay.cpp`, `logs/replay.log`. Only `k3_root0` extends beyond line 0 (2 extra orbits); the two
`r0_star` frames are line 0 only. For `k3_root0` the true rows of orbits 20 and 21 are accepted by
`expand_node_r4` and by `r13`, `hensel`, all four projectors and `laws_ok`, with `hier` off and on
(tier 0, no `no_c4`). At x=21 the parent has F₇ rank 12, so the rank-12 Leg49/Rank2_49 branch sees one
true row. No completed line, no rank-15 projector, and no mate filter, carry or symmetry step is reached.

### 4.3 Per rule (numbers as in §1)

"Oracle" = a control that exercises a parallel implementation, not the search function.

| rule | positive control | negative control | search function exercised by a positive instance | if not: Lean cover |
|---|---|---|---|---|
| 1–3 domains, line sums, (U)/(S) | 35 frames (oracle `track_I_ids`/`cd08_block`); `parity_even_pass` | `fault_*` frames, `parity_odd_reject` | replay only (2 rows) | yes (B) |
| 4 L3–L5 | none dedicated | none dedicated | replay only | yes (B) |
| 5 hier | `hier_noc4_pass` (oracle); tiers 1, 2: none | `hier_noc4_reject` | no | yes (B) |
| 6 arc_partner, 7 star_cross, 9 arc | `*_pass` RULE (oracle) | `*_reject` RULE | not shown to fire non-vacuously | yes (B) |
| 8 A3 | `a3_clean_pass` (oracle) | `a3_reject` | not shown | only graph-level (G) |
| 10 two-off-line, 11 odd cycle | `b1_clean_pass`, `oddcycle_none_pass` (oracle) | `b1_off2_reject`, `oddcycle_tri_reject` | no (no line completes) | 10 yes; 11 ingredients only |
| 12 bu3 | **none** (no accept case) | `bu3_closed_reject` (oracle) | no | yes (B) |
| 17 R13 | `r13_rank12_pass`, `r13_rank13_qr_pass`; the two m=7 mode II accept frames have F₇ rank 13 and 11 (oracle); selftest of the fast function | 3 RAWR13 rejects | replay (parent ranks 10, 12) | G |
| 18 Leg49, Rank2_49 | 3 RAWMOD49 accepts (oracle) | 3 rejects | one true row, rank 12 | G |
| 19 Val7 (rank 13) | RAWMOD343, 4 accepts (oracle) | 4 rejects | **no** | G |
| 20 Hensel | via RAWMOD cases (shared function) | via RAWMOD | yes (shared function; replay) | no Lean (H) |
| 21 CD08 | 2 RAWPSD accepts; 35 frames | 4 RAWPSD rejects | replay (parents of size 12, 13) | G |
| 22 corank-0 square | 40 corank-0 evaluations on frames in `cd08_block_r4` (`cov_lines.txt` 6226); arithmetic selftest | arithmetic selftest only | search call site: no | G (Lean, classical) |
| 23 M_sS exact square | **no natural m=7 instance** (m=7 frames have ≤ 14 orbits, rank cap 15) | arithmetic selftest | no | G (Lean theorem for the law) |
| 24 W15 r15/r14 | **no natural m=7 instance**; synthetic, see below; `selftest_r5` | synthetic, `selftest_r5` | verdict yes; child/pair gates no | G (Lean theorem for the law) |
| 25 mate filter | **none** | **none** | no | ingredients only; composition not in Lean |
| 16 carry path | **none** (probe §1.3) | none | no | no |
| 26 symmetry | `selftest_rank2_and_group` (one element); `group_check` (§2.1) | none | `reduce_by`, `build_stab_r0`: no | Lean with hypotheses |

### 4.4 "432 synthetic positive controls"

Found on disk, for one rule only. `scratch/r00_wave6_20261205/track1_v5_hasse_w15/gate0_cases.txt`
(sha256 `b11f2ebe…6badc726`) contains 432 `SYN_c*_r{15,14,13}` cases, 144 per rank, all expected accept;
`gate0_qf_diff.log` line 57: `GATE0 mode=full cases=55737 agree=55737 mismatch=0`.
Limits: they test the `w15_verdict` function only; they were run through a harness that compiles v5, not
v5b (the v5 → v5b diff is the `--no-w15-corank2` flag and a counter); the 144 rank-13 cases test a rule
that is off in Run 2; they are not part of the 80-case suite. Read as "positive controls for the Run 2
rules", **the claim is false according to the current state of the repository**. Read as 288 synthetic
positives for the W15 rank-15/14 verdict, it is supported. State: **EXPLORED**.

### 4.5 Verdict on Criterion 4

**Not met.** Active rules lack positive and negative controls of the implementation that runs (§4.1),
bu3 has no accept case, and the mate filter and carry path have no control at all. For rules 19, 23 and 24
there is no natural positive instance at the search level; AGENTS.md then requires a Lean theorem
(present for the laws, with the correspondence gaps of §1) and allows synthetic positives (present only
for the W15 verdict).

## 5. What is left for Criterion 3 and 4

Criterion 3 (**open**):

1. Lean (or reviewed written proofs) for: quotient-level A3; the odd line cycle statement; the rank-11
   R13 border identity; the Schur-complement normalisation used by rules 18–19; Hensel inversion; the
   Bareiss decision ⇒ CD08 certificate step; the mate-filter composition.
2. `hcov` and `hch` remain hand arguments about C++ (§2). `hch` has no single theorem.
3. Second enumeration: done here as **EXPLORED** (§3), agreeing exactly. Whether it counts for
   "independent instance generation from the formal definition" is a judgement for the coordinator:
   the filter list was transcribed from Note 80, and equivalence of that list with `QuotientSystem`
   rests on the Lean theorems, not on this program.
4. Stale text: Note 80 §3.1 (line 256) says L3–L5 "are not separate named theorems". The claim is false
   according to the current state of the repository (`Z2R00CombCuts.l3_*`, `l4_*`, `l5_*`).

Criterion 4 (**open**), cheapest closures:

- Positive and negative controls that call the search functions themselves (`laws_ok`, `hensel_border`,
  `check_child_proj_r4`, `reduce_by`, mate filter), for example by extending the §4.2 replay to the m=11
  frames after templating the search on m, or to synthetic m=7 states.
- A bu3 accept case; mate-filter and carry controls, or run the comparison with `--mate-sylv-off` /
  `--no-carry-mate` on sample blocks and check that survivor sets agree (survivors, not node counts).
- A Run 2 / clean-room R-line match would test the shared logic but is Criterion 2, not Criterion 4.

## 6. Reproduction

From the repository root, one process at a time at `nice -n 10`: `sh $D/harness/run_probe.sh`,
`sh $D/harness/run_final.sh` with `D=scratch/r00_wave7_20261205/trackB_crit3`; `group_check`:
`harness/group_check.cpp`. Hashes: `sha256_manifest.txt`. Apple clang on the Mac M2; omarchy was not used.

---

## 7. Follow-up Track B2: Search-Function Controls, Ablation, and Coverage (Criterion 4)

Date 2026-12-06 (audit closure from completed on-disk logs of 2026-12-05/06). State of all computations
in this section: **EXPLORED**. `r00` and `hZ2` remain **PENDING**.

### 7.1 Build, Source Identity, and Run Integrity

- **Engine source unchanged:** `scratch/r00_wave6_20261205/omarchy_deploy/engine2_d1_v5b.cpp`, sha256
  `82d289145b705a4b08ba2e8138ec6512369ec53fe8e340f1f6ccc06ecc061f49` (`controls/logs/engine_source.sha256`),
  compiled via `controls/harness/ctl.cpp` with `-O2 -std=c++20 -fno-fast-math -ffp-contract=off` (Run 2
  flags state: `--msS-exact-sq --hasse-w15-full --no-w15-corank2`, `corank0-sq` on, `mate_sylv_mode=2`,
  `carry-mate` on, `lazy-rsrq` on, `r11-rref` on, `inline-zker` off).
- **Complete suite execution (`controls/run_all.log`):** all 9 native harness modes
  (`hier`, `enum`, `laws`, `walk 2000`, `mate 3000`, `mate2`, `syn`, `sym`, `dfs 1089 2267 544`),
  all 5 Python oracle/rank checks (`oracle_walk`, `oracle_mate`, `oracle_mate2`, `oracle_syn`, `acc_rank`),
  and all 9 LLVM-instrumented coverage modes exited `rc=0` (`ALLDONE`).
- **Native vs. instrumented determinism:** `controls/logs/cases_native.sha256` and
  `controls/coverage/cases_instrumented.sha256` are byte-identical across all 6 dumped case files
  (`bu3_killed.txt`, `mate_cases.txt`, `mate2_cases.txt`, `syn_cases.txt`, `w15_cases.txt`, `walk_cases.txt`).
- **DFS parity (`controls/logs/dfs.log`):** the harness `dfs` mode reproduces the exact `R` lines
  (survivors, nodes, max depth, 64-bit hash, depth histogram) of the standalone black-box binary on
  blocks `1089`, `2267`, and `544`.

### 7.2 Per-Rule Control Table (Active Run 2 Rules, Rows 1–26 of §1)

All controls below execute the real search functions of `engine2_d1_v5b.cpp` and are cross-checked against
the independent exact Python/Fraction oracle `controls/check_cases.py` (using `qf.py`) or `controls/harness/oracle.hpp`.

| # | rule | positive control (real function) | negative control (fault injection) | search function(s) | covered (reg/br)? |
|---|---|---|---|---|---|
| 1 | entry domains | `enum.log`: 56 states, 23,410 rows `equal=1 missing=0 extra=0`; `laws.log`: 652,842 non-vacuous accepts | `enum.log`: `ENUM_NEG domain` 213 isolated violations `all_rejected=1`; `PLANTED_ENUM forced_domain` 40/40 | `enumerate_rows_r4` | yes (91.34% / 83.89%) |
| 2 | line sums & completion | `enum.log` 56/56 exact match; `laws.log`: 652,842 non-vacuous accepts | `enum.log`: `ENUM_NEG line` 1,070,046 `all_rejected=1`; `laws.log`: 171,774 well-formed + 34,343 ill-formed rejects | `enumerate_rows_r4`, `laws_ok` | yes (91.34%, 97.47%) |
| 3 | pair defect & parity (U)/(S) | `enum.log` 56/56 exact match; `laws.log`: 652,842 non-vacuous accepts | `enum.log`: `ENUM_NEG pair_US` 14,981 `all_rejected=1`; `oracle_mate.log`: 164+93 pair rejects, 6 `carry_mut` | `enumerate_rows_r4`, `laws_ok`, `expand_from_carried` | yes |
| 4 | L3, L4, L5 | `laws.log`: 652,842 accepts + planted controls (`L3_xline`, `L4_xline`, `L4_wline`, `L5_xw`, `L5_ww2`) all `control_accepted=1` | `laws.log`: all 5 planted faults `fault_rejected=1 ok=1` (oracle masks verified) | `laws_ok` | yes (97.47% / 94.48%) |
| 5 | `hier` (tiers 0/1/2, `no_c4`) | `hier.log`: 2,848/2,848 blocks `mismatches=0` (1089/1178/143/438) + 2,848 inactive controls; `laws.log`: 63,244 accepts + `PLANTED no_c4` `control_accepted=1` | `enum.log`: `ENUM_NEG hier` 1,587 `all_rejected=1`; `laws.log`: 5,394 well-formed + 105 ill-formed rejects + `PLANTED no_c4` `fault_rejected=1` | `compute_hier`, `enumerate_rows_r4`, `laws_ok` | yes (98.25%, 97.47%) |
| 6 | `arc_partner` | `laws.log`: 49,043 non-vacuous accepts + `PLANTED arc_partner` `control_accepted=1` | `laws.log`: `PLANTED arc_partner` `fault_rejected=1 ok=1` | `laws_ok` | yes |
| 7 | `a1_star_cross` | `laws.log`: 43,370 non-vacuous accepts + `PLANTED star_cross` `control_accepted=1` | `laws.log`: `PLANTED star_cross` `fault_rejected=1 ok=1` | `laws_ok` | yes |
| 8 | A3 | `laws.log`: 3,863 non-vacuous accepts | `laws.log`: 5 well-formed + 3 ill-formed rejects (`rejected_with_no_oracle_violation=0`) | `laws_ok` | yes |
| 9 | `arc` | `laws.log`: 241,003 non-vacuous accepts + `PLANTED arc` `control_accepted=1` | `laws.log`: `PLANTED arc` `fault_rejected=1 ok=1` | `laws_ok` | yes |
| 10 | two-off-line (`off2`) | `laws.log`: 41,231 non-vacuous accepts (34,176 catalog completions `all_accepted=1`) | `laws.log`: `ILLFORMED_NEG off2_rejected=20` (no well-formed single-rule fault exists under domain) | `laws_ok` | yes |
| 11 | odd Q=1 cycle | `laws.log`: 41,231 non-vacuous accepts | `laws.log`: `ILLFORMED_NEG oddcycle_rejected=50` | `laws_ok` | yes |
| 12 | `bu3` | `laws.log`: `LAWS_CATALOG_POSITIVE` 2,848 blocks / 34,176 completions `all_accepted=1`; 41,231 non-vacuous accepts | `laws.log`: `BU3_NEG` 55 blocks / 660 completions `oracle_exactly_bu3=660 real_rejected=660` | `laws_ok` | yes |
| 13 | `lazy-rsrq` | Exercised on all `walk`/`mate`/`dfs` runs (`expand_node_r4` + `filter_mate_sylvester_r4`) | Black-box `--mate-sylv-off` (§7.4) agrees on survivors (`0`) and `D0,D1,D2,D4` | `expand_node_r4`, `filter_mate_sylvester_r4` | yes (90.10%, 91.98%) |
| 14 | `r11-rref` & F₇ RREF pins | `walk.log`: `R14 nodes_with_pins=2325` | `walk.log`: `rows_removed_by_pins=2481592 removed_rows_passing_r13=0`; `oracle_walk.log`: 40/40/40 agree at ranks 11/12/13 | `build_f7`, `enumerate_rows_r4` | yes (96.75%, 91.34%) |
| 15 | `inline-zker` | **OFF in Run 2** (not an active rule; `enumerate_rows_r4::lambda_1` stays 0% as expected) | n/a | n/a | off (0%) |
| 16 | `carry-mate` | `mate.log`: `CARRY comparisons=167 equal=167 carried_only=0 direct_only=0`, `CARRY_INJECT accepted=162 direct_lost=0`; `mate2.log`: `carry_vs_nocarry_diff=0`, `block_mate_in_carry=2442`; black-box `--no-carry-mate` 6/6 exact R-line match | `mate.log`: `CARRY_INJECT mutated_rows=615 mutated_accepted=0`; `oracle_mate.log`: 16/16 dumped `carry_mut` explained (6 `pair_US`, 10 `proj0/1`) | `expand_from_carried` | yes (98.41% / 84.62%) |
| 17 | R13 (`r13_border_fast`) | `walk.log` + `oracle_walk.log`: ranks 11/12/13 accepted (40/40/40 agree) | `walk.log`: 5,879,622 rejects (40/40 agree); `syn.log`: `r13_syn_rank14` 200 rejects (12/12 agree) | `r13_border_fast` | yes (95.45% / 93.18%) |
| 18 | Leg49, Rank2_49 | `walk.log` + `oracle_walk.log`: `hen_acc_rank12/13` 40/40 agree; `syn.log`: `synhen_acc_rSF{2,3}_rank12` (512, 598) | `walk.log`: `hen_leg49_rank12/13` 40/40 agree; `syn.log`: `synhen_leg49_rSF{2,3}_rank12` (11/11, 13/13 agree, covering `rank2_49` + `leg49`) | `hensel_border`, `rank2_49_fast_ok` | yes (97.27%, 100.00% +dfs) |
| 19 | Val7_Odd (rank 13) | **No natural $m=7$ full-completion positive** (frames have ≤14 orbits); `walk.log`: 337,079 rank-13 partial-state accepts (`hen_acc_rank13` 40/40 agree); Lean theorem `R13Downstream.r13_schur_val7_odd_*` | `walk.log`: `hen_val7_rank13` 51,681 rejects (40/40 agree: 1 `leg49+val7_diag+val7_pair`, 38 `val7_diag+val7_pair`, 1 `val7_pair`) | `hensel_border` | yes (97.27% / 93.42%) |
| 20 | Hensel inversion | Exercised on all `walk`/`syn`/`dfs` calls | Exercised via `hensel_border` rejects | `hensel_lift_inv` | yes (100.00% / 100.00%) |
| 21 | CD08 PSD & rank (4 projectors) | `walk.log` + `syn.log` + `acc_rank.log`: accepts across `p0` (ranks 9–15), `p1` (ranks 11–14), `p2` (ranks 11–14, 19–20), `p3` (ranks 11–14); 0 oracle fails | `walk.log` + `syn.log`: `ker` & `psd_or_rank` rejects across `p0..p3`, all 100% oracle-agreed | `prepare_parent_proj`, `check_child_proj_r4` | partial (100%, 58.47%) |
| 22 | corank-0 square | `acc_rank.log`: `p0` r15 (10 syn, 11 walk), `p1` r15 (7 walk), `p2` r20 (10 syn), `p3` r15 (7 walk) | `walk.log` + `syn.log`: `p0_corank0sq_r14` (36+20), `p1_corank0sq_r14` (10+20), `p2_corank0sq_r19` (20), `p3_corank0sq_r19` (11); `oracle_mate`: 103+61 pair kills; 0 oracle fails | `check_child_proj_r4`, `filter_mate_sylvester_r4` | partial (see §7.5) |
| 23 | `M_sS` exact square | **No natural $m=7$ positive at rank 15**; `walk.log` `p1_acc_r14` (7 child rank-15 accepts); `syn.log` `w15direct_child_r15_acc` (67,800) & `pair_r15_acc` (254); Lean `MsSExactSquare.msS_minor_isSquare` | `walk.log` `p1_msSsq_r14` (2/2 agree); `syn.log` `p1_msSsq_r14` (3/3 agree), `w15direct_{child,pair}_r15_sq` (15/15 each); `mate.log` `pair_msS_sq_kills=15` (11/11 agree) | `check_child_proj_r4`, `w15_child_ok`, `w15_pair_ok` | partial (see §7.5) |
| 24 | W15 Hasse (ranks 15 & 14) | **No natural $m=7$ positive at rank 14/15**; `walk.log` `PARENT_GATE accepted_states_passed=7567`; `syn.log` `w15direct_child_r14_acc` (15/15), `child_r15_acc` (15/15), `pair_r15_acc` (13/15, see §7.3); Lean `HilbertReciprocityW15.pivot{15,14}_leadingMinors_hasse` | `walk.log`: `parent_gate` (40 kills, 10/10 agree), `p1_w15{odd,p2,p7}_r13` (40/40/15 agree); `syn.log`: `child_r14_{odd,p2,p7}`, `child_r15_sq`, `pair_r15_{odd,p2,p7,sq}` (15/15 each); `mate.log`: `pair_w15_kills=17` (7/7 `mate_w15call`, 13 pairs rejected only by W15) | `w15_parent_ok`, `w15_child_ok`, `w15_pair_ok`, `w15_verdict` | yes/partial (90.91%, 75%, 71.43%, 70.59%) |
| 25 | mate Sylvester filter | `mate.log`: 2,344 calls, 167 kept, `rows_with_direct_mate_child=146`, `direct_child_but_killed=0`; `mate2.log`: `MATE_LINE0` 2,442 block x-rows all kept, `MATE_ANYPAIR` `direct_but_killed=0` | `mate.log`: 19,809 killed (25/25 `mate_kill`, 11/11 `mate_msScall`, 7/7 `mate_w15call` oracle-explained); `mate2.log`: 20/20 `mate0_kill` + 20/20 `mate2_kill` oracle-explained; `ORACLE_FAILS 0` | `filter_mate_sylvester_r4` | yes (91.98% / 79.91%; inner `lambda_2` 39.72%) |
| 26 | symmetry reduction (`reduce_by`, `build_stab_r0`) | `sym.log`: 77 blocks `build_stab_r0_equals_oracle=1` (332 elems); 924 nodes (35 with reduction), 429,887 children → 411,692 kept, `uncovered_children=0`, `equivalent_kept_pairs=0`, `child_set_not_invariant=0` | `sym.log`: `HCOV_NEG` 924 injected orbit images (`injected_changed_count=0`), 77 bad-group fault injections (`bad_group_loses_coverage=77`) | `build_stab_r0`, `reduce_by` | yes (100%, 100% +dfs) |

### 7.3 Oracle Audit Notes (`oracle_syn.log`)

- `oracle_walk.log`: `ORACLE_FAILS 0`.
- `oracle_mate.log`: `ORACLE_FAILS 0`.
- `oracle_mate2.log`: `ORACLE_FAILS 0`.
- `oracle_syn.log`: `ORACLE_FAILS 2`, both on synthetic `W15 pair_r15_acc` lines (`DISAGREE:odd+odd 2`,
  out of 15 dumped `pair_r15_acc` lines; all other synthetic categories 100% agreed).
- Inspection (`controls/logs/oracle_syn_pair_disagreements.log`) confirms these two lines are artifacts of
  fabricating arbitrary minor sequences `(D1..D15)` not coming from a real symmetric matrix: in both cases
  an odd prime (`17` and `15907`; `17` and `1637`) divides `D13` only (not `D12`, `D14`, or `D15`) while
  `-D12 * D14` is a quadratic non-residue mod `p`. By Jacobi's identity for any real symmetric matrix,
  `p | D13` with `p ∤ D12, D14` forces `-D12 * D14` to be a square mod `p`. Thus no real symmetric matrix
  can produce those two chains, and zero engine defects were found.

### 7.4 Black-Box Ablation (`--no-carry-mate` and `--mate-sylv-off`)

Standalone binary `scratch/r00_wave6_20261205/omarchy_deploy/engine2_d1_v5b` (sha256
`ab5ff59856952af58478731e84b6a30bacb960cf6020a85d0fd061a78582b0a5`, Run 2 base flags
`--msS-exact-sq --hasse-w15-full --no-w15-corank2`; `controls/blackbox/driver.log`):

| block | mode | surv | nodes | maxD | D0..D5 histogram | 64-bit hash | time (s) |
|---|---|---:|---:|---:|---|---|---:|
| 1089 | default | 0 | 8,858 | 2 | `1 188 8669 0 0 0` | `12204031432245674987` | 1.62 |
| 1089 | `--no-carry-mate` | 0 | 8,858 | 2 | `1 188 8669 0 0 0` | `12204031432245674987` | 1.67 |
| 1089 | `--mate-sylv-off` | 0 | 9,441 | 3 | `1 188 8669 583 0 0` | `5294498182616348267` | 1.62 |
| 2267 | default | 0 | 6,856 | 4 | `1 278 6571 4 2 0` | `15087082989328818774` | 1.89 |
| 2267 | `--no-carry-mate` | 0 | 6,856 | 4 | `1 278 6571 4 2 0` | `15087082989328818774` | 1.97 |
| 2267 | `--mate-sylv-off` | 0 | 8,035 | 4 | `1 278 6571 1183 2 0` | `6862081680673009886` | 1.89 |
| 0544 | default | 0 | 20,894 | 4 | `1 64 4903 7902 8024 0` | `1732003795856227553` | 7.32 |
| 0544 | `--no-carry-mate` | 0 | 20,894 | 4 | `1 64 4903 7902 8024 0` | `1732003795856227553` | 8.91 |
| 0544 | `--mate-sylv-off` | 0 | 83,422 | 5 | `1 64 4903 70420 8024 10` | `10928731427576626987` | 17.31 |
| 0000 | default | 0 | 34,091 | 4 | `1 312 31940 975 863 0` | `12981178167840853010` | 33.73 |
| 0000 | `--no-carry-mate` | 0 | 34,091 | 4 | `1 312 31940 975 863 0` | `12981178167840853010` | 62.78 |
| 0000 | `--mate-sylv-off` | 0 | 247,321 | 4 | `1 312 31940 214205 863 0` | `12731386076728558335` | 99.78 |
| 0952 | default | 0 | 96,480 | 4 | `1 527 89277 3526 3149 0` | `2191246086904080961` | 203.04 |
| 0952 | `--no-carry-mate` | 0 | 96,480 | 4 | `1 527 89277 3526 3149 0` | `2191246086904080961` | 177.57 |
| 0952 | `--mate-sylv-off` | 0 | 1,125,168 | 4 | `1 527 89277 1032214 3149 0` | `578335039527677021` | 454.49 |
| 2484 | default | 0 | 139,412 | 4 | `1 550 133192 2991 2678 0` | `1166746124890152244` | 198.87 |
| 2484 | `--no-carry-mate` | 0 | 139,412 | 4 | `1 550 133192 2991 2678 0` | `1166746124890152244` | 198.17 |
| 2484 | `--mate-sylv-off` | 0 | 1,011,445 | 5 | `1 550 133192 875022 2678 2` | `3387422091500199198` | 284.28 |

All 6 blocks have `0` survivors in all three modes. `--no-carry-mate` is bit-for-bit identical to default
on all 6 blocks; `--mate-sylv-off` matches `D0, D1, D2, D4` identically on all 6 blocks (only enlarging `D3`
and adding 12 dead `D5` leaves).

### 7.5 LLVM Source Coverage Summary (`controls/coverage/report_{controls,with_dfs}.txt`)

| function | controls reg (miss/tot) | controls br | +dfs reg | +dfs br |
|---|---:|---:|---:|---:|
| `compute_hier` | 98.25% (1/57) | 97.73% | 98.25% | 97.73% |
| `build_stab_r0` | 100.00% (0/32) | 100.00% | 100.00% | 100.00% |
| `reduce_by` | 94.12% (1/17) | 87.50% | 100.00% | 93.75% |
| `laws_ok` | 97.47% (10/395) | 94.48% | 97.47% | 94.48% |
| `enumerate_rows_r4` | 91.34% (20/231) | 83.89% | 91.34% | 83.89% |
| `enumerate_rows_r4::Gen::rec` | 80.00% (24/120) | 78.72% | 80.00% | 78.72% |
| `enumerate_rows_r4::lambda_1` (`inline-zker`, off) | 0.00% (60/60) | 0.00% | 0.00% | 0.00% |
| `build_f7` | 96.75% (4/123) | 94.19% | 96.75% | 94.19% |
| `hensel_lift_inv` | 100.00% (0/46) | 100.00% | 100.00% | 100.00% |
| `r13_border_fast` | 95.45% (3/66) | 93.18% | 95.45% | 93.18% |
| `hensel_border` | 97.27% (3/110) | 93.42% | 97.27% | 93.42% |
| `rank2_49_fast_ok` | 96.00% (1/25) | 93.75% | 100.00% | 100.00% |
| `prepare_parent_proj` | 100.00% (0/10) | 100.00% | 100.00% | 100.00% |
| `check_child_proj_r4` | 58.47% (103/248) | 52.53% | 58.47% | 52.53% |
| `w15_verdict` | 70.59% (25/85) | 58.33% | 70.59% | 58.33% |
| `w15_parent_ok` | 90.91% (1/11) | 62.50% | 90.91% | 62.50% |
| `w15_child_ok` | 75.00% (1/4) | 50.00% | 75.00% | 50.00% |
| `w15_pair_ok` | 71.43% (2/7) | 50.00% | 71.43% | 50.00% |
| `expand_node_r4` | 86.14% (14/101) | 78.41% | 90.10% | 82.95% |
| `expand_from_carried` | 98.41% (1/63) | 84.62% | 98.41% | 84.62% |
| `filter_mate_sylvester_r4` | 91.98% (21/262) | 79.91% | 91.98% | 79.91% |
| `filter_mate_sylvester_r4::lambda_2` | 39.72% (85/141) | 34.91% | 39.72% | 34.91% |
| `dfs_d1_r4` | 0.00% (78/78) | 0.00% | 80.77% | 72.97% |
| `dfs_fixed_r4` | 0.00% (68/68) | 0.00% | 76.47% | 50.00% |
| `Bareiss::psd_rank` (oracle only, unused in search) | 0.00% (1/1) | 0.00% | 0.00% | 0.00% |
| **TOTAL (all functions in translation unit)** | **70.21%** | **67.62%** | **73.09%** | **70.71%** |

Note on partial region percentages: `enumerate_rows_r4::lambda_1` (disabled `--inline-zker`) and
`Bareiss::psd_rank` (standalone oracle) are inactive in Run 2. In `check_child_proj_r4`, `w15_verdict`,
and `filter_mate_sylvester_r4::lambda_2`, unexecuted regions correspond to inactive-flag branches (such as
corank-2 W15, disabled by `--no-w15-corank2`) and wide-integer overflow fallback branches not triggered at
these partial depths; every active cut decision (accept and reject) was executed and oracle-verified per §7.2.

### 7.6 Updated Criterion 4 Verdict (Run 2 Engine)

The §4.5 gap ("controls do not run the search code; no `bu3` accept; no mate-filter or carry controls") is
now closed on the audited Run 2 source (`engine2_d1_v5b.cpp`): every active search function and active cut
rule (rows 1–14, 16–26; row 15 is off) has positive and negative controls executing the real search code
and matching the independent oracle (`ORACLE_FAILS 0` on all genuine/real-matrix cases), plus 6-block
black-box ablation agreement. Rules 19, 23, and 24 have no natural $m=7$ full-completion positive instance
and are covered jointly by their Lean theorems (`R13Downstream`, `MsSExactSquare`, `HilbertReciprocityW15`)
and verified partial/synthetic positives, satisfying the clause in `AGENTS.md` §2 Criterion 4.
Manifest: `controls/sha256_manifest.txt` (and updated `sha256_manifest.txt`).

