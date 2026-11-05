# Note 57. Every triangle in a grid: t-free blocks and a triangle-centred relaxation

Date 2026-11-05. Worktree `.worktrees/hz2-cubes`, branch `feat/hz2-cube-and-conquer`, nothing committed.
Scripts: `scripts/z2_triangle_l2/`. Logs, JSON metadata and CNF hashes: `~/conway_scratch/triangle_l2_20261105/`.
Mac only, nice 10. No omarchy run. No drat-trim. No Lean file.

Target (problem_K_ge_4.md, t-free form): every triangle Δ of an srg(99, 14, 1, 2) lies in a 3×3 grid, δ(Δ) ≥ 1.
With Theorem P′ and the ten certificates of note 47 §1 this would remove r00–r07.

Status of the target: **PENDING**. No type of r00–r07 is removed by this note. hZ2: **PENDING**.

## Short answer

1. Hand derivation, k = 14, no involution (§1). In the (−4)-eigenspace, lines through a common point are orthogonal, and the 18 lines through the vertices of Δ other than Δ sum to 0. Their Gram matrix is 4I − M, and its kernel is spanned by the components ("blocks") of the support of M. Each block has the same number s of lines at each vertex of Δ, and δ(Δ) is the number of blocks with s = 1. This is the block structure of notes 23–25, stated at an arbitrary triangle without t. Hence δ(Δ) = 0 if and only if the block pattern at Δ is (6), (4,2), (3,3) or (2,2,2). The (3,3) exclusion in the notes uses t-orbits and does not transfer.
2. The line law holds at an arbitrary triangle by a variance count that uses only the W–X Gram matrix E^T E, which the link fixes (§2). Every far vertex has exactly s neighbours on the lines of each block. This needs k = 14. The k-general counts behind it hold on 1,206 control triangles with 0 failures (EXPLORED).
3. A triangle-centred relaxation (§3). It keeps every λ/μ equation for pairs not inside W: level 2 (L2) has all of them, level 1 (L1) drops those that involve A_W. The encoder accepts real k = 22 graphs (L1: 24/24 triangles; L2: Γ₄ 4/4), and Paley(9) at k = 4 (6/6). At k = 4 it gives SAT without δ = 0 and INFEASIBLE with δ = 0. At k = 14 it refutes the S1 negative control at L1 (Kissat and CP-SAT, 9.2 s) and at L2 (Kissat).
4. Gate 0 fails on the known point (§4). With the link of a Γ′ triangle fixed and only the W-incidences free, neither Kissat (8 min 36 s, 611,540 conflicts, killed) nor CP-SAT (900 s, 2 workers, UNKNOWN) found a solution. By the rule of prompt 44, no k = 14 δ = 0 target run has a meaningful verdict. None reached one: five τ_B cases of L1, each about 17.5 min and 2.7M–3.4M conflicts; unsplit L1 and L2; all killed.

What this rules in and out: nothing about δ ≥ 1 is decided. The relaxation L2 is new: notes 22, 37, 51 and 53 never include the A_W-dependent equations for pairs (x, w). But the method that would decide it does not pass its own gate.

## 1. The 18 lines at a triangle (hand, k = 14, t-free)

E = E_{−4} = (3I − A + J/9)/7 is the projection onto the (−4)-eigenspace. For a line ℓ put u_ℓ = E χ_ℓ. From A² + A − 12I = 2J:

- ⟨u_ℓ, u_m⟩ = (3|ℓ ∩ m| − e(ℓ, m) + 1)/7, where e(ℓ, m) is the number of edges between ℓ and m. So |u_ℓ|² = 4/7. For lines meeting in a point, e = 4 and the inner product is 0. For disjoint lines it is (1 − e)/7, and e = 3 (a prism) gives −2/7.
- Σ_{ℓ ∋ p} χ_ℓ = 7e_p + Ae_p, so Σ_{ℓ ∋ p} u_ℓ = 3 E e_p. Summing over p ∈ Δ gives Σ u_ℓ = 0 over the 18 lines through a vertex of Δ other than Δ. Check: E(6χ_Δ + χ_X) = 0 by direct computation with Aχ_X = 12χ_Δ + 3χ_X + 6χ_W.

The concurrent-orthogonality and the zero sum are special to k = 14. At k = 22, in the (−5)-eigenspace, the meeting inner product is nonzero, and the sum over the 30 lines at Δ is 3u_Δ.

**Grid criterion.** Three lines with pairwise e = 3 have u-sum of norm 3·4/7 + 6·(−2/7) = 0. So the union U of three pairwise parallel lines has E χ_U = 0, and A χ_U = 3χ_U + 1: inside U every vertex has 4 neighbours, and outside exactly 1. Then each matching edge pq between two of the lines has its triangle vertex in U, so the matchings close into columns and U is a grid. Conversely, the rows of a grid are pairwise parallel. So a grid through Δ is the same as two lines T₁, T₂ with Δ, T₁, T₂ pairwise parallel. It is also the same as one line at each of A, B, C (other than Δ) with u-sum 0.

**Gram matrix.** Lines ℓ_A ∋ A and ℓ_B ∋ B other than Δ are disjoint, and e(ℓ_A, ℓ_B) = 1 + |f_AB(ℓ_A ∖ A) ∩ (ℓ_B ∖ B)|. Write M_AB(i, j) ∈ {0, 1, 2} for the second term on the τ-edges i of X_A and j of X_B. Row and column sums are 2. With 7⟨·,·⟩ the Gram matrix of the 18 vectors is G = 4I − M, where M has the blocks M_AB, M_AC, M_BC and row sums 4. So G ⪰ 0, and ker G is spanned by the indicator vectors of the connected components of the support graph of M (Perron–Frobenius on M/4). If a component has a_C, b_C, c_C lines at A, B, C, double counting the row sums gives a_C = b_C = c_C = s_C. A component with s = 1 is a triple (i, j, k) with M_AB(i, j) = M_AC(i, k) = M_BC(j, k) = 2, and that is a grid. Hence

  δ(Δ) = #{blocks with s = 1},  Σ s = 6.

δ(Δ) = 0 if and only if the pattern is (6), (4,2), (3,3) or (2,2,2). Note 23's τ = 3 theorem removes (3,3) at anchors through the fixed vertex a, using t-orbits. Nothing here removes it at an arbitrary triangle.

For each block, f_C = s χ_Δ + χ_{S_C} satisfies A f_C = 3 f_C + s·1, where S_C is the set of 6s points of X on the block's lines. This is the weighted intriguing-set form of the block law.

## 2. The line law from E^T E alone (hand, k = 14)

Let E be the W × X incidence. The link determines E^T E = 2J + 12I − A_XX − A_XX² − D, where D is the block-diagonal J on the three parts. Its PSD-ness and its commutation with A_XX are automatic, so E^T E gives no constraint by itself. For a block C let n_C(w) = |N(w) ∩ S_C|. Then

  Σ_w n_C(w) = 6s(k − 4),  Σ_w n_C(w)² = 6s(k − 4) + 60s² − 60s.

The second identity sums E^T E over S_C × S_C. Inside each part, a non-adjacent pair has exactly one common far neighbour, which gives 3(4s² − 4s). Across parts, M = 2 − adj − c with Σ adj = 2s and Σ c = 6s per ordered pair, which gives 6(8s² − 8s). With |W| = (k − 2)(k − 4)/2 = 60 at k = 14, the mean is s and the variance is 0. So n_C(w) = s for every w (line law, t-free). At k = 22 the mean is 3s/5, and the variance s(4 − 0.4s)/15 vanishes only at s = 10.

Screen (EXPLORED; `blocks_check.py`, 300 random triangles per k = 22 control, seed 5, and all of Paley(9)): both identities, the equal split a_C = b_C = c_C, and δ = #{s = 1} hold with 0 failures on 1,206 triangles. Patterns seen: Γ′ (1,1,8) 180, (1,9) 78, (1¹⁰) 42; Γ₃ (1⁴,6) 225, (1,1,4,4) 50, (1¹⁰) 25; Γ₄ (1⁶,4) 175, (1⁴,6) 99, (1¹⁰) 26; BvLS (1¹⁰) 300; Paley(9) (1) 6. Every control triangle has at least one s = 1 block. The controls never show a pattern with all s ≥ 2.

## 3. The relaxation

Labels as in note 48: Z = {0..11}, f_AB = f_AC = id, τ_A the matching z ↔ z xor 1, and W identified with the 60 non-edges of τ_A. All of these are without loss of generality. The free variables are τ_B, τ_C, σ (b_y ~ c_x), the incidences W–X_B and W–X_C, and at L2 also A_W.

- L1: the equations for every pair inside Δ ∪ X (their W-terms use only incidences), the bound ≤ 2 for pairs (x, w), and degrees on Δ ∪ X.
- L2: the equations for every pair not inside W, and every degree. This is all srg equations except the 1,770 pairs inside W.
- δ = 0 forbids, for each τ_A-edge {2i, 2i+1}, the conjunction TB(2i, 2i+1) ∧ TC(2i, 2i+1) ∧ S(2i, 2i) ∧ S(2i+1, 2i+1).
- τ_B case split: one canonical τ_B per cycle type of τ_Bτ_A, a partition of 6, 11 cases. This is sound: the centraliser of τ_A (order 46,080) acts on all fixed parts of the encoding and on the δ = 0 clauses.

`encode.py` (pysat CNF, sequential counters for bounds ≤ 3, totalizers above) and `cpmodel.py` (CP-SAT 9.15, `~/conway_scratch/venv_cpsat`) build the same model. Sizes at k = 14: L1 211,500 variables and 655,326 clauses; L2 734,430 variables and 2,119,446 clauses.

| check | instance | result |
|---|---|---|
| plant | Paley(9), L2, 6 triangles | accepted 6/6, δ = 1 each |
| plant | Γ′, Γ₃, Γ₄, BvLS, L1, 6 triangles each | accepted 24/24 |
| plant | Γ₄, L2, 4 triangles (δ = 4, 10, 6, 6) | accepted 4/4; grid count in encoding = δ |
| k = 4 | CP-SAT plain / δ = 0 | OPTIMAL / INFEASIBLE |
| S1 control, k = 14 | Kissat L1, Kissat L2 | `s UNSATISFIABLE` both (not DRAT-checked) |
| S1 control, k = 14 | CP-SAT L1 | INFEASIBLE, 9.2 s |
| known point, k = 22 | Kissat, Γ′ link fixed, L1 | no verdict, killed at 516 s, 611,540 conflicts |
| known point, k = 22 | CP-SAT, same | UNKNOWN at 900 s |
| target, k = 14 | Kissat L1 δ = 0, τ_B ∈ {(6), (4,2), (3,3), (2,2,2), (1⁶)} | no verdict; killed at about 1,055 s, 2.70M–3.42M conflicts |
| target, k = 14 | Kissat L1 δ = 0 and L1 plain (unsplit), L2 δ = 0 | no verdict; killed (quiet mode, no conflict counts) |

The S1 control is a known UNSAT of the same family: a grid through Δ and a far vertex with no neighbour in it. The known point is a real graph's triangle. The plant only evaluates a real graph's values; it does not search.

## 4. Verdict on the method

The known-point gate fails for both solvers. A target timeout therefore says nothing, and a target UNSAT would also need the gate before it could be believed. Every target run was stopped. They also blocked the `waitfree` queue of prompt 44 (note 56), which waits for foreign Kissat processes.

The difficulty sits in the W-incidence design, three bijections W → non-edges with prescribed pair counts. It is the t-free analogue of C3b (note 53 §5), which was also undecided by exact search. L2 adds A_W on top. Changing the method, rather than repeating encode-run-timeout, is the open option here. One example is a design-theoretic construction of the incidences from the block pattern.

## 4b. The far graph's spectrum is fixed by the link (later pass, same day)

Let H = A_W (the graph induced on W) and E = A_{WX}. Two consequences of A² + A − (k−2)I = 2J, restricted to W × X and W × W, hold for every k:

- HE = 2J − E(I + A_X). So for an eigenvector y of the link A_X with eigenvalue θ, Σy = 0 and Ey ≠ 0, the vector Ey is an eigenvector of H with eigenvalue −1 − θ.
- H² + H − (k−2)I = 2J − EEᵀ. On ker Eᵀ ∩ 1^⊥, H has only the two nontrivial eigenvalues r₁ > r₂ of the graph.

E kills χ_{X_A} − χ_{X_B} and χ_{X_A} − χ_{X_C}. At k = 14 it also kills the r − 1 differences of block indicators (line law), but those vectors give −1 − 3 = −4 = r₂, so in both cases

  Spec(H) = {k − 6} ∪ {r₁^a, r₂^b} ∪ (−1 − Spec(A_X) with one 3 and two 0's removed),  a + b = |W| − |X| + 2.

The trace gives a = 18, b = 8 at k = 14, and a = 72, b = 50 at k = 22. **Neither depends on the link.** The spectrum of the far graph is a function of the link spectrum and gives no constraint on δ: trace congruences tr Hᵖ ≡ 0 (mod p) reduce to identities, and interlacing with G is automatic since Spec(A_X) ⊂ [−3, 3]. The r-dependence of a appears only for k ≠ 14 (coefficient 4 + r₂, which vanishes at k = 14), the same degeneracy as in problem_K_ge_4.md.

Check (EXPLORED): `scripts/z2_triangle_l2/wspec.py`, 4 triangles each of Γ₄, Γ₃, Γ′, BvLS, 0 mismatches (log `~/conway_scratch/triangle_l2_20261105/wspec.log`). This route needs no repeat.

W–W pairs, not in L1 or L2. Two far vertices share at most 2 link neighbours, and if they share 2 they are non-adjacent with no common far neighbour. With t_j the number of far pairs sharing j link points, t₂ = #{cross-part non-edges x, y of X with no common link neighbour} and t₁ = 1620 − 2t₂ are fixed by the link. The W-edges with a common link neighbour number n₁ = 144 + 3n₃. The count of common far neighbours, Σ c_W = 60·C(8,2) = 1680, then reduces to t₁ + 2t₂ = 1620, an identity. These first-order W–W counts give no constraint (hand count). The constraint itself has not been added to any encoding.

Literature search on 2026-11-05 (arXiv 2608.11211 and the general web) found no statement that every triangle of an srg(99,14,1,2) lies in a 3×3 grid.

## 5. Status

| item | state |
|---|---|
| δ(Δ) ≥ 1 for every triangle; no isolated line; r00–r07; hZ2 | PENDING |
| §1: concurrent lines orthogonal in E_{−4}; 18-line sum 0; grid ⇔ three pairwise parallel lines; ker(4I − M) = blocks, δ = #{s = 1} | hand derivation, k = 14, t-free; not formalized |
| §2: line law n_C(w) = s from E^T E | hand derivation, k = 14, t-free; k-general identities EXPLORED on 1,206 triangles, 0 failures |
| §3 encoder: plants, k = 4, S1 control | EXPLORED (no DRAT) |
| §3 targets at k = 14, δ = 0 | EXPLORED, no verdict; method fails Gate 0 |
| §4b: Spec(A_W) determined by Spec(A_X), a = 18, b = 8 at k = 14 | hand derivation, k-general; control check EXPLORED (16 triangles, 0 mismatches); gives no constraint on δ |
