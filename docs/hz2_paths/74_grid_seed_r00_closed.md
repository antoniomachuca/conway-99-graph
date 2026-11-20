# Note 74: grid seed for r00 (Idea A), state on 2026-11-20

**Do not repeat this route.** A grid H that avoids a was used as a rigid seed for r00 (K = ∅), in analogy with S1. The seeded branch γ ≥ 1 becomes small (about 3·10⁹ nodes). The complementary branch γ = 0 is r00 with no grid at all, and it keeps the full r00 estimate (3.3·10¹³). Neither the G3 rows nor a "no grid" pruning rule cuts anything that CD08 does not already cut. All computations are **EXPLORED** (Knuth estimates, a single implementation). The hand derivations are **PENDING** (not in Lean). **No K-type was removed; r00–r03 and hZ2 stay PENDING.**

Scratch directory: `.worktrees/hz2-cubes/scratch/gridseed_20261120/` (gitignored). Engine: Worker B's `wb_engine.py` (C0–C7), read-only.

## 1. Hand derivations (PENDING)

- **G3 (k = 14).** A vertex outside a grid H has exactly one neighbour in H. At most one follows from λ = 1, μ = 2; exactly one follows because 9(k − 4) = 90 = n − 9.
- **Foot.** A grid avoiding a meets N(a) in exactly one vertex p (by G3 applied to a); its other 8 vertices are far.
- **H ∩ tH = ∅.** Two grids meet in 0, 1 or 3 vertices, and a t-invariant intersection of odd size would contain a fixed point other than a.
- **Matching.** The H–tH edges form a perfect matching, p ↔ tp and x ↔ tπ(x), where π is a fixed-point-free involution on H∖{p}. The N(a)-labels of the 8 cells partition N(a)∖{p, tp}: 4 singletons (cells adjacent to p) and 4 pairs.
- **Grids through a ⟺ K.** A grid through a with lines i, j consists of a, the 4 vertices of lines i and j, and the 4 far vertices of base c = (i, j). It requires Q[2c, 2c+1] = 2, that is, c ∈ K. **In r00 every grid avoids a, so γ = 0 means G has no grid at all.** With note 46 (#grids = 231 − (3b + n₃)/18), the γ = 0 branch is 3b + n₃ = 4158.

## 2. T1: seed enumeration (EXPLORED)

`t1_gridseed.py`, 30–50 s. The foot is p = n0, by the S₇ ⋉ 2⁷ symmetry of r00.

| Stage | Count |
|---|---|
| Candidates (105 π × 693 labellings) | 72 765 |
| Two cells in one orbit | 12 285 |
| λ ≤ 1 / μ ≤ 2 on the 31 vertices a ∪ N(a) ∪ H ∪ tH | 47 441 (all μ) |
| Partner pair that is a mate (forbidden for K = ∅) | 350 |
| CD08 exact PSD on the 8 seed orbits: M_sQ / M_rS / M_sS / M_rQ | 1 874 / 8 / 0 / 0 |
| **Survivors** | **10 807, i.e. 974 classes** under D4 (the grid stabilizer of p) × S₆ ⋉ 2⁶ |

- The rank bounds are vacuous on 8 orbits (8 < 15).
- **Completeness.** Up to S₆ ⋉ 2⁶, a labelling is a loopless multigraph on the 8 cells with degrees (1,1,1,1,2,2,2,2). There are 510 such multigraphs, and the 693 labellings hit all of them.
- **Controls** (q0_ctl.pkl, 708 seeds): λ/μ 0 failures, Q/S convention 0 mismatches, minimum CD08 eigenvalue +0.025, negative control (one added edge) 200/200 detected.
- **Bug fixed.** A first run reported λ/μ failing on every control seed. The control harness listed p and tp twice, and each duplicated pair counted as a μ violation. The enumeration itself did not have this bug.

## 3. T2: Knuth sizing (EXPLORED)

`t2_knuth.py`. The order is the one Worker B used for r00 (R_0 block, then R_1, then the rest), with no levers.

| Branch | Estimate | Walks |
|---|---|---|
| r00 baseline (reproduction) | 3.29·10¹³ ± 5.3·10¹² | 300 (Worker B: 3.09·10¹³) |
| γ = 0 with the "no grid off a" rule | 3.29·10¹³, identical walk by walk | 300 |
| γ ≥ 1, sum over the 974 classes | ≈ 2.8·10⁹ (heavy tail; 15 classes die at depth 0) | 974 × 20 |
| γ ≥ 1, uniform over the 10 807 labelled seeds | 4.2·10¹⁰ ± 1.6·10¹⁰ (median 1.5·10⁸) | 3 000 |

Why it fails:
- **G3 is implied by CD08.** Once the seed is placed, every child that passes CD08 already satisfies the G3 rows Σ(Q ± s·S) = 2(1 − [line 0]), 2. The 3 000 walks with and without G3 are identical, and 0 of 790 depth-0 children violate it. This is consistent with Aχ_H = 3χ_H + 𝟙: χ_H lies in eigenspaces whose PSD/rank conditions CD08 already imposes.
- **The "no grid" rule never fires.** A grid needs at least two N2 cells outside R_0 ∪ R_1, since line 1 has only 2 vertices. So in this order no grid can close before orbit 23. Walks die at orbit 16–17, where the M_sS rank wall is. Also, 0 of the 2 903 R_0 blocks contain a grid.

Gate 0 of the grid detector:
- control graphs: 2904/2904 grid vertices found;
- fault injection (30% of far-far edges removed): 626/626 found, 0 false positives on 3246 vertices;
- T1 seeds: the incremental detector fires at the eighth orbit in 400/400 cases and never earlier.

The G3 sum encoding agrees with direct adjacency on 1 283 364 control rows.

## 4. Idea D (from existing logs, no new runs)

Source: `probe_witness` logs of r04 and r06. Rank kills need at least 16 orbits, and 85% (r04) and 50% (r06) of all prunes happen at exactly 16 orbits. Cuts with support ≤ 12 orbits are 0.9% (r04) and 8.3% (r06); with pschur they rise to 24% and 40%. Repeated (pattern, vertex) pairs compress the cut set by only 1.13× and 1.37×, so there is no recurring small pattern and no candidate lemma.

## 5. Do not repeat

- Grid-seeded Knuth or search for r00 with G3 rows. CD08 already contains G3.
- A "no grid" pruning rule in the usual R_0 → R_1 order. It cannot fire before orbit 23.
- Mining r04–r07 cut logs for small forbidden patterns (Idea D).

Not tested: an order built to close grids before orbit 16. The rule is negative, since it only removes branches that complete a grid, so a gain there is unlikely.

## 6. What remains open

r00 now reduces to the question: **does every r00 configuration contain a grid?** If it does, what is left of r00 is the γ ≥ 1 search, about 3·10⁹ nodes. Equivalently, a grid-free r00 would need 3b + n₃ = 4158. Note 41 §7.2 shows that b and n₃ are free in all known equations, and note 41 §8 shows that no count polynomial in k fixes them. So this needs an ingredient specific to k = 14. No such ingredient is known.

## 7. Attempt on that question (2026-11-20): no ingredient found

**It is not a simplification.** By the Knuth numbers of §3, the grid-free branch is nearly all of r00 (3.3·10¹³ against 3·10⁹). Proving that every r00 configuration contains a grid is therefore r00 itself, restated.

**The literature expects the opposite.** Conjecture 3.4.4 of arXiv:2604.23037 (v2) says that a srg(99,14,1,2) contains no Paley(9) ≅ K₃□K₃ subgraph, that is, no grid. It is unproven: the only experiment is a 12 h SAT timeout, with no certificate. Its Theorem 3.4.2, a hand proof, excludes only the "Paley(9) pattern", in which every frame closes to a grid (n₃ = 0, Makhnev's (*)). If the conjecture is true, "every r00 configuration contains a grid" can hold only vacuously.

Hand facts from the attempt (PENDING, not in Lean):
- **Kernel form.** Let N be the 99 × 231 point–line incidence matrix. Then NNᵀ = 7I + A, so N has rank 99 and ker N, the −3 eigenspace of the line graph, has dimension 132. A nonzero kernel vector has support at least 6. Support exactly 6 happens only for a grid, with rows minus columns. The argument: each point of the support is on at least 2 support lines, and no three lines pairwise meet in three distinct points. **So grid-free means that every nonzero vector of a 132-dimensional subspace of ℝ²³¹ has weight at least 7.** No known tool forces a weight-6 vector.
- **Quadrangle proof of Reimbayev (6).** Every non-adjacent pair spans a unique induced 4-cycle, so there are 2079 of them. Each has two opposite-edge line pairs, and each pair has 2 or 3 cross edges. Hence n₃ + 3n₁ = 2·2079 = 4158.
- **Frames.** Σ over the 2079 frames of σ equals 6n₁ = 8316 − 2n₃. A grid is a frame with σ = 4. So a grid-free configuration has n₃ ≥ 1040 and b = n₁ ≤ 1039.
- **Frames at a in r00.** σ(a; c) = 2·Q[2c, 2c+1] ∈ {0, 2}. All 21 t-invariant 4-cycles are the mate quadrangles, and none lies in a grid.

- **Extremal form (eigenvalue bound).** The idempotent of the eigenvalue −4 is P₋₄ = (3I − A)/7 + J/63 ⪰ 0. For a vertex set S with |S| = s this gives 2e(S) ≤ 3s + s²/9; for s = 9, e(S) ≤ 18. Equality means χ_S ∈ ⟨𝟙⟩ ⊕ E₃, i.e. Aχ_S = 3χ_S + 𝟙.
  - Then a non-adjacent pair in S cannot have a common neighbour outside S, so both of its common neighbours lie in S.
  - Counting 2-paths inside S gives 54 = 18·t + 36, so t = 1: every edge of S lies in a triangle of S.
  - Hence S ≅ srg(9,4,1,2) = K₃□K₃.

  So **a grid is exactly a 9-set with 18 edges, and grid-free means that every 9-set spans at most 17 edges.**
  - The frame 9-sets (v, its two lines, the 4 far vertices) span 14 + σ edges, and their average is 14 + (8316 − 2n₃)/2079.
  - Pigeonhole forces a grid as soon as that average exceeds 17, i.e. n₃ ≤ 1039. This is the same open bound as above.
  - Any other family of 9-sets whose average edge count can be computed and exceeds 17 would be the missing ingredient. None is known; by note 41 §8, families whose edge sums are polynomial in k cannot work.

None of these facts bounds b or n₃ from above, or forces a frame with σ = 4.

## 8. Logical status of the question, and the branch γ ≥ 1 in MRV order (2026-11-20)

**The question cannot be answered from the γ ≥ 1 side.**
- "Every r00 configuration contains a grid" is the same statement as "the grid-free part of r00 is empty". That part is the 3.3·10¹³ tree.
- A "no" answer would require exhibiting a grid-free r00 configuration, which would be a quotient system for a Conway 99-graph.
- Exhausting γ ≥ 1 does not decide the question. If that branch is empty, it shows that r00 equals grid-free r00, and nothing more.

**MRV order on the seeded branch** (`t2_knuth.py seedmrv`, logs `t2_mrv_part0..5.log`; EXPLORED: Knuth estimates, 4 walks per class):

| | fixed order (§3) | MRV |
|---|---|---|
| γ ≥ 1, sum over the 974 classes | 2.8·10⁹ | 2.3·10⁹ |
| same, without the 5 largest classes | 1.9·10⁹ | 7.2·10⁸ |
| median per-class ratio (fixed / MRV) | | 5.8; MRV is smaller on 788 of 974 classes |
| unseeded r00 (`freemrv`, 20 walks) | 3.3·10¹³ | 8.3·10¹² ± 2.4·10¹² |

MRV shrinks the typical class but not the heavy tail. The grid-free branch drops by about 4× and stays out of reach.

**Exhaustive DFS calibration** (`t3_dfs.py`, full MRV; EXPLORED: single implementation, floating-point CD08 filter):

| class | nodes | max depth | completions | Knuth estimate, fixed / MRV |
|---|---|---|---|---|
| 279 | 9 | 2 | 0 | 57 / 9 |
| 37 | 46 | 4 | 0 | 54 / 50 |
| 653 | 521 | 7 | 0 | 56 / 744 |

**Cost.**
- Fixed order: one `children()` call costs about 1.7 ms in Python. Exhausting γ ≥ 1 would take about 2.8·10⁹ × 1.7 ms ≈ 55 core-days.
- Full MRV: about 0.15 s per node, which is worse.
- Worker B's C++ engine (`cd08_engine.cpp`) is specialized to r04, with a fixed 14-orbit base and precomputed R1 columns. It does not run r00 seeds without new candidate-generation code.

This was not run. Running it would not answer the question, and the result would at best be EXPLORED.
