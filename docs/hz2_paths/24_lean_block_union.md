# Path 24. Lean: line law, block law, block-union parity

Task A1 (`lean-linelaw`), 2026-10-28/29. This note covers the formalization of note 23 §1–§3 (`docs/hz2_paths/23_kempty_vertex.md`) in three new modules: `Conway/LineLaw.lean`, `Conway/Z2BlockLaw.lean` and `Conway/Z2BlockUnion.lean`. No other Lean file was edited. `Conway.lean` was not edited either, so the root module does not import the three modules yet and the root target was not built with them. No SAT solver, drat-trim, Python control run or commit was made.

## Short answer

The line law, the two block lemmas BL1 and BL2, the block law and block-union parity are now Lean theorems. All 146 printed axiom sets are subsets of [propext, Quot.sound]: **PROVED (choice-free)**. Block-union parity says that at no matching edge i is a set of three other edges a union of blocks. Theorem P′ (`Z2Q0Deg3.noKDeg3`) follows from it as a corollary (`noKDeg3'`, same statement). These results restrict the block pattern at each anchor. They do not exclude the patterns that remain, (1,1,4), (1,5), (6), (4,2) and (2,2,2), and they refute no CNF. **hZ2 stays PENDING.**

## Main theorems

| Lean name | content (note 23) | status |
|---|---|---|
| `LineLaw.lineLaw` (Conway/LineLaw.lean:544) | line law LL3: for a line L = {p, q, r} of a Conway graph A, a weight g ≤ [x ∈ N(L)] constant on the A-edges inside N(L), and w ∈ W(L): 6 · Σ_y g(y) A(w, y) = Σ g | PROVED (choice-free), [propext, Quot.sound] |
| `Z2BlockLaw.bl1` | BL1: `BlockClosed X i T` iff the weight `gT i T` is constant on the edges inside N(L₀), L₀ = {a, 2i, 2i+1} | PROVED (choice-free), [propext, Quot.sound] |
| `Z2BlockLaw.blockLaw` | LL3 at L₀ for a union of blocks T ∌ i: t_T(v) + Σ_y [y meets i] [ot i y ∈ T] X(v, y) = \|T\| for v off edge i | PROVED (choice-free), [propext, Quot.sound] |
| `Z2BlockLaw.bl2` | BL2: for s ≠ i, {s} is a block at i iff the edge-pair {i, s} has kind 2 (`K2 X (bidx i s)`) | PROVED (choice-free), [propext, Quot.sound] |
| `Z2BlockLaw.blockClosed_pull` | block closure transported along matching-preserving relabellings | PROVED (choice-free), [propext, Quot.sound] |
| `Z2BlockUnion.no_union_edge0` | parity count at edge 0, T₀ = {1, 2, 3}: S = 27 + 12 + 24 = 63 is odd while every orbit term is even | PROVED (choice-free), [propext, Quot.sound] |
| `Z2BlockUnion.noBlockUnion3` | block-union parity at every edge i and every three distinct edges s1, s2, s3 ≠ i | PROVED (choice-free), [propext, Quot.sound] |
| `Z2BlockUnion.noKDeg3'` | Theorem P′ again: no edge with three kind-2 edge-pairs | PROVED (choice-free), [propext, Quot.sound] |
| `Z2BlockUnion.kdeg2_single`, `kdeg2_pair` | K-degree 2 at i (kind-2 pairs {i, s1}, {i, s2}): no other edge is a singleton block and no two other edges form a union of blocks; with `noBlockUnion3`, the four remaining edges form one block, pattern (1,1,4) | PROVED (choice-free), [propext, Quot.sound] |
| `Z2BlockUnion.kdeg1_single`, `kdeg1_pair`, `kdeg1_quad` | K-degree 1 at i: no singleton, pair or quadruple among the five other edges is a union of blocks; with `noBlockUnion3` (triples) and complements, pattern (1,5) | PROVED (choice-free), [propext, Quot.sound] |
| `Z2BlockUnion.kdeg0_single` | K-degree 0 at i: no singleton block; with `noBlockUnion3` the pattern is (6), (4,2) or (2,2,2) | PROVED (choice-free), [propext, Quot.sound] |
| exclusion of (1,1,4), (1,5), (6), (4,2), (2,2,2) | not attempted here (see note 25 for the hand work) | PENDING |
| hZ2 (`NoInvolutionOneFixed`) | | PENDING |

The pattern statements are stated as the separate negations listed above, not as one theorem enumerating the partitions. A reader who wants "the blocks at i form the partition (1,1,4)" must combine `kdeg2_single`, `kdeg2_pair` and `noBlockUnion3` by hand (the union of blocks of the four remaining edges has no proper nonempty sub-union). That combination is not formalized.

## How k = 14 enters

The only k = 14 input of the chain is `LineLaw.lineLaw`, through `ConwayAdj (block_A X)`. It is used once, in `Z2BlockLaw.blockLaw`, and through it in `Z2BlockUnion.step4B` (Step 4 at T₀: k(v) + k(tv) + e_T(v) = 3). The other steps of `Z2BlockUnion` use λ = 1 and μ = 2 through `sq_eq` and `inc` (`wnb10B`, `sum_kkB` = 60, `sum_kk2B` = 84, `sum_kmaB` = 8, `sum_kmB` = 24, `sum_pairsB` = 12) and kernel tables fixed to the 84-vertex block labelling (`par_data`, `sum27`, `sK` = 102, and the tables of the T₀ section). The k-general identities were not screened on the 363 control involutions in this task. The brief's control rule is therefore checked only to this extent: the one k = 14 step is the line law, and note 23 records it with the factor (k − 14) visible.

## Proof structure of Z2BlockUnion

1. `kk_on` replaces the twin facts of `Z2Q0Deg3.twinT_of_KT`: if y meets edge 0, then y has one neighbour {0, z} (`inc`), and closure of T₀ gives k(y) = [ot 0 y ∈ T₀].
2. `step4B` is `blockLaw` at T₀ with |T₀| = 3 and the kernel identity [y meets 0][ot 0 y ∈ T₀] = tA(y) + tA(flip84 y).
3. The second moment `sum_kk2_all` (= 96 over all 84 far vertices) uses `sq_eq` and the kernel value Σ_{j,j' ∈ tA} K(j, j') = 102. The parts over pin 0 and pin 1 are 6 each (from `kk_on`), which leaves 84 on W.
4. `fo_evenB` (from `par_data` and `step4B`) and `fo_sumB` (= 63) contradict each other.
5. `noBlockUnion3` relabels in two stages, `swapE i` and then `pperm (ep0 …)`, using `Z2BlockLaw.blockClosed_pull`. One kernel table `tset_data` covers all (i, s1, s2, s3).
6. The corollaries use `bl2`, `blockClosed_or` (unions), `blockClosed_not` (complements) and `blockClosed_congr'` (only values off i matter).

## Builds (wrapper `scratch/lead_bounded_long_20261011.py`, 2 GiB physical footprint, 1800 s)

| module | command | stem | rc | wall time | peak physical footprint |
|---|---|---|---|---|---|
| Conway.LineLaw | `lake build Conway.LineLaw` | `ll_build01` | 0 | 4.06 s | 73,154,368 B |
| Conway.Z2BlockLaw | `lake build Conway.Z2BlockLaw` | `bl_build02` | 0 | 20.43 s | 1,673,143,360 B |
| Conway.Z2BlockUnion | `lake build Conway.Z2BlockUnion` | `bu_build01` | 0 | 8.15 s | 1,116,790,272 B |

Logs and JSON are in `scratch/hz2_p24/<stem>.log/.json`. `bl_build02` is the rebuild after the docstring axiom labels were synced. The earlier `bl_build01` (rc 0, 35.16 s, 1,690,854,464 B) was built from the same proofs. Z2BlockLaw peaks at 1.67 GB, about 82 % of the cap. Each build shows 0 occurrences of `Classical.choice` and 0 of `sorryAx`. No `sorry`, `axiom`, `native_decide`, `by_cases` or `grind` occurs in the three files.

Failed iterations, for the record: `bl_a01` was killed at the memory limit (2.19 GB), because kernel `decide` ranged over `B_val`/`M_val`. It was fixed by restating those lemmas with `pin` and the twin test. `bu_a01` and `bu_a02` failed with elaboration errors (a `rw [← s1]` rewrote the literal 1 inside `pin 1`; implicit-argument failures).

## `#print axioms` output (every named theorem)

Copied from the `lake build` logs. Each file keeps its `#print axioms` lines at the end.

### LineLaw (45 theorems, from scratch/hz2_p24/ll_build01.log)

| theorem | `#print axioms` |
|---|---|
| `Matrix99.LineLaw.ind_self` | none |
| `Matrix99.LineLaw.ind_ne` | none |
| `Matrix99.LineLaw.sum_ind` | [propext, Quot.sound] |
| `Matrix99.LineLaw.sum_inL` | [propext, Quot.sound] |
| `Matrix99.LineLaw.le_one_cases` | [propext, Quot.sound] |
| `Matrix99.LineLaw.pair_le` | [propext, Quot.sound] |
| `Matrix99.LineLaw.squeezeL` | [propext, Quot.sound] |
| `Matrix99.LineLaw.sq_tab` | none |
| `Matrix99.LineLaw.zo` | none |
| `Matrix99.LineLaw.symmA` | none |
| `Matrix99.LineLaw.le1` | [propext, Quot.sound] |
| `Matrix99.LineLaw.ne_of_adj` | none |
| `Matrix99.LineLaw.sq` | [propext, Quot.sound] |
| `Matrix99.LineLaw.deg` | [propext, Quot.sound] |
| `Matrix99.LineLaw.degc` | [propext, Quot.sound] |
| `Matrix99.LineLaw.no_two` | [propext, Quot.sound] |
| `Matrix99.LineLaw.inL_le` | none |
| `Matrix99.LineLaw.off_line` | [propext, Quot.sound] |
| `Matrix99.LineLaw.dL_le` | [propext, Quot.sound] |
| `Matrix99.LineLaw.inN_eq` | none |
| `Matrix99.LineLaw.inN_one` | [propext, Quot.sound] |
| `Matrix99.LineLaw.inLN_le` | [propext, Quot.sound] |
| `Matrix99.LineLaw.inN_le` | [propext, Quot.sound] |
| `Matrix99.LineLaw.part` | [propext, Quot.sound] |
| `Matrix99.LineLaw.inW_one` | [propext, Quot.sound] |
| `Matrix99.LineLaw.sum_part` | [propext, Quot.sound] |
| `Matrix99.LineLaw.split_term` | [propext, Quot.sound] |
| `Matrix99.LineLaw.e_gen` | [propext, Quot.sound] |
| `Matrix99.LineLaw.e_line` | [propext, Quot.sound] |
| `Matrix99.LineLaw.cubic` | [propext, Quot.sound] |
| `Matrix99.LineLaw.w_two` | [propext, Quot.sound] |
| `Matrix99.LineLaw.sum_inN_row` | [propext, Quot.sound] |
| `Matrix99.LineLaw.sum_nb` | [propext, Quot.sound] |
| `Matrix99.LineLaw.card_N` | [propext, Quot.sound] |
| `Matrix99.LineLaw.card_W` | [propext, Quot.sound] |
| `Matrix99.LineLaw.ctc` | [propext, Quot.sound] |
| `Matrix99.LineLaw.g_cases` | [propext, Quot.sound] |
| `Matrix99.LineLaw.g_row` | [propext, Quot.sound] |
| `Matrix99.LineLaw.u_N` | [propext, Quot.sound] |
| `Matrix99.LineLaw.u_line` | [propext, Quot.sound] |
| `Matrix99.LineLaw.lineLaw1` | [propext, Quot.sound] |
| `Matrix99.LineLaw.sum_u` | [propext, Quot.sound] |
| `Matrix99.LineLaw.sum_gu` | [propext, Quot.sound] |
| `Matrix99.LineLaw.sum_uu` | [propext, Quot.sound] |
| `Matrix99.LineLaw.lineLaw` | [propext, Quot.sound] |

### Z2BlockLaw (52 theorems, from scratch/hz2_p24/bl_build02.log)

| theorem | `#print axioms` |
|---|---|
| `Matrix99.Z2BlockLaw.onI_le` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.ot_data` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.onI_flip` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.ot_flip` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.pin_np` | [propext] |
| `Matrix99.Z2BlockLaw.nbr_ot` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.half_cnt` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.ot_cnt` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.half_tw` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.tw_p0` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.nbr_data` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.etr_fst` | none |
| `Matrix99.Z2BlockLaw.swap_p` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.rho_invol` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.swap_back` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.bidx_data` | [propext] |
| `Matrix99.Z2BlockLaw.e0_data` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.same0_data` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.same1_data` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.flip1_data` | [propext] |
| `Matrix99.Z2BlockLaw.rep0_data` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.onI0` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.sumI` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.tb_le` | none |
| `Matrix99.Z2BlockLaw.tb_false` | none |
| `Matrix99.Z2BlockLaw.tb_inj` | none |
| `Matrix99.Z2BlockLaw.single_etr` | none |
| `Matrix99.Z2BlockLaw.blockClosed_congr` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.sum99` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.gT_root` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.gT_nbr` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.gT_far` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.inN_root` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.inN_nbr` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.inN_far` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.inW_far` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.line_qr` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.gT_sub` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.bl1` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.sum_half` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.sum_far` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.blockLaw` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.onI_pull` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.ot_pull` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.blockClosed_pull` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.pull_pull` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.pairAt_of_K2` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.over0` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.bl2_0_mpr` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.pair_of_closed` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.bl2_0_mp` | [propext, Quot.sound] |
| `Matrix99.Z2BlockLaw.bl2` | [propext, Quot.sound] |

### Z2BlockUnion (49 theorems, from scratch/hz2_p24/bu_build01.log)

| theorem | `#print axioms` |
|---|---|
| `Matrix99.Z2BlockUnion.T0_0` | [propext] |
| `Matrix99.Z2BlockUnion.card_T0` | [propext] |
| `Matrix99.Z2BlockUnion.tA_T0` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.tA_on` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.gfar_T0` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.tcv_T0` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.sum_tA` | none |
| `Matrix99.Z2BlockUnion.sP0` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.sP1` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.sK` | [propext] |
| `Matrix99.Z2BlockUnion.sPa` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.tb_sq` | none |
| `Matrix99.Z2BlockUnion.pin0_on` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.pin1_on` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.kk_on` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.on_kk2` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.on_kkm` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.step4B` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.wnb10B` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.sum_kkB` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.sum_tA_kk` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.sum_kk2_all` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.sum_kk2B` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.sum_kmaB` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.sum_kmB` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.sum_pairsB` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.fo_evenB` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.fo_sumB` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.no_union_edge0` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.ep0_zero` | [propext] |
| `Matrix99.Z2BlockUnion.tset_data` | [propext] |
| `Matrix99.Z2BlockUnion.pperm_p` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.etr_ne0` | [propext] |
| `Matrix99.Z2BlockUnion.noBlockUnion3` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.blockClosed_or` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.blockClosed_not` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.blockClosed_congr'` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.tset_or3` | none |
| `Matrix99.Z2BlockUnion.tset_or2` | none |
| `Matrix99.Z2BlockUnion.quad_data` | none |
| `Matrix99.Z2BlockUnion.block_of_K2` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.no_three_singles` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.noKDeg3'` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.kdeg2_single` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.kdeg2_pair` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.kdeg1_single` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.kdeg1_pair` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.kdeg1_quad` | [propext, Quot.sound] |
| `Matrix99.Z2BlockUnion.kdeg0_single` | [propext, Quot.sound] |

