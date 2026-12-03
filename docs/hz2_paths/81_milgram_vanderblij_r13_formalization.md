# Note 81 — Formalization of Milgram's Formula, van der Blij's Theorem, and the `r00` 7-Adic Obstructions (`M1–M9` & Mathlib4 PR Stack) (2026-12-03)

- **Branch:** `feat/aut-trivial-reduction`.
- **`r00` ($K = \emptyset$):** **PENDING** (Run 1 active on `omarchy` + Mac overnight).
- **`hZ2` (`NoInvolutionOneFixed`):** **PENDING**.
- **C++ search engines (`engine1_d1*`, `engine2_d1*`):** **EXPLORED**.
- **Formalization status (`AGENTS.md` §2):**
  - All 9 promoted Lean 4.33.1 modules under `ConwayLattice/ConwayLattice/` (`M1–M9`, umbrella `ConwayLattice.R13`): **PROVED (classical)** across 166/166 public declarations (`152` `[propext, Classical.choice, Quot.sound]`, `10` `[propext, Quot.sound]`, `1` `[propext]`, `3` no axioms; `0` `sorry`, `0` `sorryAx`, `0` custom axioms, `0` warnings). Independently audited from scratch with verdict **`PASS`** (`scratch/trackA_m9_promote_20261203/audit/AUDIT_REPORT.md`).
  - Upstream Mathlib4 4-PR stack ported to `mathlib4` `master` (`8b31bd71`, `leanprover/lean4:v4.37.0-rc2`): **PROVED (classical)** across 69/69 public declarations + tests (`[propext, Classical.choice, Quot.sound]`, `0` warnings, `0` `sorry`, `mk_all --check`, `lint-style`, and `batteries/runLinter` passed on every branch). Staged exclusively on `antoniomachuca/mathlib4` (no upstream PR opened automatically).
- **What this note does NOT prove:** These modules prove the mathematical soundness of the 7-adic Schur/oddity pruning rules (`R13`, `R13+Leg`, `Leg49`, `Rank2_49`, unconditional `Val7_Odd`, and `r = 12` $O(49)$ invariance) unconditionally on `Matrix99.Z2Quotient.QuotientSystem Q S`. They do **not** refute `QuotientSystem Q S`, `r00`, or `hZ2`, and they do **not** certify the C++ search loops.

---

## 1. Motivation and Mathematical Architecture

In Note 79 (§4) and the initial version of Note 80 (§2), the 7-adic exclusions for `r00` ($K = \emptyset$) relied on cited paper theorems rather than machine-checked proofs:
1. van der Blij's theorem for positive-definite odd unimodular lattices;
2. Conway–Sloane's oddity formula (SPLAG Chapter 15 §7) applied to the rank-22 image lattice $N = \operatorname{im}_{\mathbb{Z}}(M')$ with $\det(N) = 7^{k_N}$ and characteristic norm $B(w, w) \equiv 2 \pmod 8$;
3. odd-$p$ $\mathbb{Z}_7$ Jordan splitting yielding `R13` ($\operatorname{rank}_{\mathbb{F}_7}(M_{sS}) \le 13$, odd), `R13+Leg`, `Leg49`, `Rank2_49`, `Val7_Odd` at $r = 13$, and $O(49)$ invariance at $r = 12$.

This work eliminates every external paper citation from Note 80 §2 by formalizing the entire chain from first principles in Lean 4, without invoking $\mathbb{Q}_7$/$\mathbb{Z}_7$ Jordan-decomposition machinery or Borcherds' lattice classification.

```text
M6: QuadraticGaussSumSign       M5: EvenOrthSublattice
 (exact sign of G(1, 4m)         (rational orthogonalization +
  via jacobiTheta & Poisson)      clearing denominators, det > 0)
            \                       /
             v                     v
          M3–M4: DiscriminantGroupMilgram
           (Matrix.DiscriminantGroup, finsum Gauss sum,
            overlattice_gauss_sum, milgram_even_posDef)
                       |
                       +─────────────────────────┐
                       v                         v
                M7: VanDerBlij          M1: R13Oddity + M2: R13QuadSumF7
                 (8 ∣ n,                 (7-adic Gauss sum over F_7,
                  van_der_blij_of_posDef) phase_of_milgram, r13_of_phase)
                                                 |
                                                 v
                                          M8: R13Bridge
                                           (QuotientSystem -> Rank22System,
                                            index-2 even sublattice A_0,
                                            r13_of_quotientSystem,
                                            r13_disc_det_qr7,
                                            r13_minor14_det_zero)
                                                 |
                                                 v
                                        M9: R13Downstream
                                         (r13_leg_pivot_qr7,
                                          exists_anisotropic_gram2_factorization,
                                          leg49_schur_det_qr7,
                                          r13_schur_val7_odd_{diag,pair,linear,pow},
                                          r13_rank2_49_*,
                                          r12_{schur_mod49_invariance,leg49,rank2_49})
```

---

## 2. Theoretical Development (Milestones `M1–M9`)

### 2.1. Exact Sign of the 1-D Complex Quadratic Gauss Sum (`M6`: `QuadraticGaussSumSign.lean`)
Mathlib contained multiplicative/additive Gauss sums over finite fields (`Mathlib/NumberTheory/GaussSum.lean`), giving $|G|^2$ up to sign, but did not contain the exact sign of the complex quadratic Gauss sum $G(1, 4m)$.

For $m \in \mathbb{N}$ with $0 < m$, consider
$$
F(\varepsilon) = (2m\sqrt{\varepsilon})\,\vartheta\!\left(\frac{1}{2m} + i\varepsilon\right),
\qquad
\vartheta(\tau) = \sum_{n \in \mathbb{Z}} \exp(\pi i n^2 \tau).
$$
Evaluating $\lim_{\varepsilon \to 0^+} F(\varepsilon)$ in two ways:
1. **Residue splitting + 1-D Poisson summation** (`Complex.tsum_exp_neg_quadratic`): splitting $n = 2mk + r$ ($0 \le r < 2m$) factors out $\exp(\pi i r^2 / (2m))$ and applies Poisson summation to each Gaussian tail, yielding limit $\sum_{r=0}^{2m-1} \exp(\pi i r^2 / (2m))$.
2. **Modular transformation** (`jacobiTheta₂_functional_equation` applied twice): expresses $\vartheta(\tfrac{1}{2m} + i\varepsilon)$ via inversion, periodic shift, and second inversion, yielding limit $\sqrt{m}\,(1 + i) = \sqrt{2m}\,e^{\pi i / 4}$.

Equating both limits by `tendsto_nhds_unique` proves:
- `gauss_sum_even_rank1`: $\sum_{r=0}^{2m-1} \exp(\pi i r^2 / (2m)) = \sqrt{m}\,(1 + i)$;
- `gauss_sum_even_rank1_polar`: $\sum_{r=0}^{2m-1} \exp(\pi i r^2 / (2m)) = \sqrt{2m}\,\exp(\pi i / 4)$;
- `gauss_sum_4m'`, `gauss_sum_4m`: $\sum_{r=0}^{4m-1} \exp(2\pi i r^2 / (4m)) = \sqrt{4m}\,\exp(\pi i / 4)$.

### 2.2. Orthogonal Even Sublattices and Determinant Positivity (`M5`: `EvenOrthSublattice.lean`)
Given a symmetric positive-definite integer Gram matrix $A \in \mathrm{Mat}_n(\mathbb{Z})$:
- `Matrix.quad_even_of_symm_diag_even`: symmetric integer matrices with even diagonal satisfy $2 \mid x^\top A x$ for all $x \in \mathbb{Z}^n$.
- `Matrix.exists_orth_sublattice`: applies `BilinForm.exists_orthogonal_basis` over $\mathbb{Q}$ and clears denominators to obtain $P \in \mathrm{Mat}_n(\mathbb{Z})$ with $\det P \ne 0$ and $P^\top A P = \mathrm{diag}(d_1, \dots, d_n)$, $d_i > 0$.
- `Matrix.det_pos_of_symm_pos` / `Matrix.det_pos_of_posDef`: bridges from `(A.map (Int.cast : ℤ → ℝ)).PosDef` and proves $0 < \det A$.
- `Matrix.exists_even_orth_sublattice` / `Matrix.exists_even_orth_sublattice_of_posDef`: writes $d_i = 2 m_i$ ($m_i > 0$) when $A$ is even.
- `diag_gauss_sum_factor`: factors an $n$-dimensional diagonal Gauss sum into a product of $n$ 1-D sums.

### 2.3. Discriminant Group and Milgram's Formula (`M3–M4`: `DiscriminantGroupMilgram.lean`)
For a nonsingular symmetric integer Gram matrix $A \in \mathrm{Mat}_n(\mathbb{Z})$:
- `Matrix.discSubmodule A := LinearMap.range (Matrix.mulVecLin A)` and `Matrix.DiscriminantGroup A := (Fin n → ℤ) ⧸ Matrix.discSubmodule A`.
- `Matrix.natCard_discriminantGroup` and `Matrix.finite_discriminantGroup`: $|D(A)| = |\det A|$ via `Submodule.natAbs_det_equiv`.
- For even $A$, the quadratic and bilinear discriminant characters `Matrix.discChar A : DiscriminantGroup A → ℂ` and `Matrix.discBilin A : DiscriminantGroup A → DiscriminantGroup A → ℂ` are defined via `A.adjugate` and `det A`, satisfying polarization `Matrix.discChar_add`.
- Gauss sums use `∑ᶠ x : DiscriminantGroup A, discChar A x` (`finsum`) so no manual `[Fintype (DiscriminantGroup A)]` instance is threaded through public theorems.
- **Overlattice invariance (`Matrix.overlattice_gauss_sum`):** For any even symmetric nonsingular $A$ and any nonsingular $P$ (independent of signs of $\det A$ and $\det P$), letting $B = P^\top A P$,
  $$
  \sum_{x \in D(B)} \mathrm{discChar}_B(x) = |\det P| \sum_{y \in D(A)} \mathrm{discChar}_A(y),
  $$
  proved by summing over the isotropic subgroup $H = P\mathbb{Z}^n / B\mathbb{Z}^n \le D(B)$, showing character orthogonality kills all cosets outside $H^\perp$, and identifying $H^\perp / H \cong D(A)$.
- **Milgram's formula (`Matrix.milgram_even_posdef` / `Matrix.milgram_even_posDef`):** Combining `exists_even_orth_sublattice` ($P^\top A P = \mathrm{diag}(2m_i)$), `milgram_diagonal` (via `diag_gauss_sum_factor` + `gauss_sum_even_rank1_polar`), and `overlattice_gauss_sum` gives, for every even symmetric positive-definite $A \in \mathrm{Mat}_n(\mathbb{Z})$,
  $$
  \sum_{x \in D(A)} \mathrm{discChar}_A(x) = \sqrt{\det A}\,\exp\!\left(\frac{n\pi i}{4}\right).
  $$

### 2.4. Even Unimodular Rank Mod 8 and van der Blij's Theorem (`M7`: `VanDerBlij.lean`)
Two classical corollaries follow directly from `milgram_even_posdef`:
- `Matrix.even_unimodular_rank_dvd_eight` / `Matrix.even_unimodular_rank_dvd_eight_of_posDef`: if $A$ is even, symmetric, positive-definite, and $\det A = 1$, then $|D(A)| = 1$, so $1 = \exp(n\pi i / 4)$, hence $8 \mid n$.
- `Matrix.van_der_blij_posdef` / `Matrix.van_der_blij_of_posDef`: for any symmetric positive-definite unimodular $A$ ($\det A = 1$) and characteristic vector $w$ ($\forall x,\; x^\top A x \equiv w^\top A x \pmod 2$),
  $$
  w^\top A w \equiv n \pmod 8.
  $$
  In the odd case, `exists_index_two_even_sublattice` constructs an explicit $P$ ($\det P = 2$) such that $B = P^\top A P$ is even positive-definite with $\det B = 4$; `odd_unimodular_gauss_sum` evaluates the 4-element sum on $D(B)$ as $2\exp(\pi i\, w^\top A w / 4)$; equating with `milgram_even_posdef B` ($2\exp(n\pi i / 4)$) gives $w^\top A w \equiv n \pmod 8$.

### 2.5. 7-Adic Oddity and Bridge to `QuotientSystem` (`M1`, `M2`, `M8`: `R13Oddity.lean`, `R13QuadSumF7.lean`, `R13Bridge.lean`)
- **`R13Oddity.lean` (`M1`):** Algebraic phase calculus over $\mathbb{C}$ for 7th roots of unity (`Root7`, `e7`, `chi7`, `gauss7_sq : g^2 = -7`, `twisted_gauss7`, `diag_gauss7`, `phase_of_milgram`, `r13_of_phase`). Notably, `phase_of_milgram` needs only $g^2 = -7$, not the sign of $g$.
- **`R13QuadSumF7.lean` (`M2`):** Diagonalizes any nonsingular symmetric matrix over $\mathbb{F}_7$ (`exists_congruent_diagonal`) and evaluates the quadratic Gauss sum `quad_gauss7` and `quad_gauss7_two` ($\sum_{v \in \mathbb{F}_7^k} e_7(2 v^\top Q v) = \chi_7(\det Q)\,g^k$).
- **`R13Bridge.lean` (`M8`):** Connects directly to `Matrix99.Z2Quotient.QuotientSystem Q S`:
  - Exact integer Schur identity `V4Mat_mul_Mp_mul_transpose`: $V_4 M' V_4^\top = 64 I_7 \oplus 4 M_{sS}$, giving `rankMod7_Mp_sys`: $\operatorname{rank}_{\mathbb{F}_7}(M') = 7 + \operatorname{rank}_{\mathbb{F}_7}(M_{sS})$.
  - `exists_rank22System`: uses `Submodule.basisOfPid` on $\operatorname{im}_{\mathbb{Z}}(M')$ and $\operatorname{tr}(M') = 154 = 7 \cdot 22$ to construct integral matrices $A, B \in \mathrm{Mat}_{22}(\mathbb{Z})$ with $AB = BA = 7I_{22}$, $A$ symmetric positive-definite odd, $\det A = 7^k$ ($k = 15 - \operatorname{rank}_{\mathbb{F}_7}(M_{sS})$), and characteristic vector $w$ with $w^\top A w \equiv 2 \pmod 8$ (bridged to `Order2Frame.char_norm_sys_mod8`).
  - `milgram_phase_of_rank22System`: builds an explicit index-2 even sublattice $A_0 = P^\top A P$ ($\det A_0 = 4 \cdot 7^k$), splits the $D(A_0)$ Gauss sum into its 2-part ($2i$, from $w^\top A w \equiv 2 \pmod 8$) and 7-part ($\chi_7(\det Q')\,g^k$, via `quad_gauss7_two`), and equates with `milgram_even_posdef A_0` ($2 (\sqrt{7})^k (-i)$ since $e^{22\pi i / 4} = -i$), forcing $2 \mid k$ and $\chi_7(\det Q') = (-1)^{k/2 + 1}$.
  - **Unconditional M8 theorems on `QuotientSystem Q S`:**
    - `r13_of_quotientSystem`: $\mathrm{Odd}(\operatorname{rank}_{\mathbb{F}_7}(M_{sS})) \land \operatorname{rank}_{\mathbb{F}_7}(M_{sS}) \le 13$;
    - `r13_disc_det_qr7`: at rank 13, $\chi_7(\det Q') = 1$;
    - `r13_principal_submatrix_rank_le` and `r13_minor14_det_zero`: every principal submatrix has $\mathbb{F}_7$-rank $\le 13$ and every $14 \times 14$ principal minor vanishes mod 7.

### 2.6. Complete Downstream 7-Adic Cuts (`M9`: `R13Downstream.lean`)
All downstream cuts of Note 80 §2.2–2.4 are proved unconditionally on `QuotientSystem Q S`, avoiding $\mathbb{Z}_7$ Jordan decomposition by working with exact cleared-denominator Schur complements over $\mathbb{Z}$:
$$
\mathrm{schurEntry}\; S\; P\; x\; y = \det(M_P)\,M_{sS}(x, y) - c_x^\top \operatorname{adj}(M_P)\,c_y,
\qquad
\mathrm{J49}\; S\; P\; x\; y = \mathrm{schurEntry}\; S\; P\; x\; y / 7.
$$
1. **`R13+Leg` (`exists_unimodular_block_qr7`, `r13_leg_pivot_qr7`):** For any mod-7-nonsingular 13-pivot $P : \mathrm{Fin}\;13 \to \mathrm{Fin}\;42$, $\operatorname{rank}_{\mathbb{F}_7}(M_{sS}) = 13$ (`rankMod7_eq_13_of_pivot13`) and $\chi_7(\det M_P) = 1$.
2. **Exact rank-2 anisotropic Gram factorization (`exists_anisotropic_gram2_factorization`):** Taking the saturated $\mathbb{Z}$-orthogonal complement $K = \ker_{\mathbb{Z}}(W_{20}^\top A)$ of the 20-pivot block $\mathrm{Fin}\;7 \oplus P$ inside $\mathbb{Z}^{22}$ yields a rank-2 symmetric integer Gram matrix $Q_2 \in \mathrm{Mat}_2(\mathbb{Z})$ with $\chi_7(\det Q_2) = 1$ ($\det Q_2 \bmod 7 \in \{1, 2, 4\}$) and coordinates $\xi : \mathrm{Fin}\;42 \to \mathrm{Fin}\;2 \to \mathbb{Z}$ such that, **identically over $\mathbb{Z}$**:
   $$
   4\,\det(M_P)\,\mathrm{J49}(x, y) = \xi_x^\top Q_2 \xi_y,
   \qquad
   4\,\det(M_P)\,\mathrm{schurEntry}(x, y) = 7\,(\xi_x^\top Q_2 \xi_y).
   $$
3. **Unconditional `Val7_Odd` at $r = 13$ (Note 80 §2.4, closing Gap 1 of the earlier audit):** Because $7 \nmid 4\det(M_P)$ and $Q_2$ is anisotropic mod 7, no nondegeneracy hypothesis (`det ≠ 0`) is needed:
   - `r13_schur_val7_odd_diag_mod343`: $49 \mid \mathrm{schurEntry}\;S\;P\;o\;o \implies 343 \mid \mathrm{schurEntry}\;S\;P\;o\;o$;
   - `r13_schur_val7_odd_pair_mod343`: holds for any pair $\{o_1, o_2\}$ (degenerate or nondegenerate) and any $(x, y) \in \mathbb{Z}^2$;
   - `r13_schur_val7_odd_linear_mod343` and `r13_schur_val7_odd_pow`: for every $c : \mathrm{Fin}\;42 \to \mathbb{Z}$ and every $k \in \mathbb{N}$, $7^{2k} \mid \sum_{x, y} c_x c_y\,\mathrm{schurEntry}(x, y) \implies 7^{2k+1} \mid \sum_{x, y} c_x c_y\,\mathrm{schurEntry}(x, y)$.
4. **`Leg49` and `Rank2_49` at $r = 13$ (Note 80 §2.3):**
   - `leg49_schur_det_qr7`, `r13_schur_anisotropic_mod7`, `r13_schur_leg49_minor_qr7` (bridging to `Conway.Z2D1Reduction`);
   - `r13_rank2_49_minor3_zero_int` (every $3 \times 3$ minor of $\mathrm{J49}$ vanishes over $\mathbb{Z}$), `r13_rank2_49_minor3_zero_mod7`, `r13_rank2_49_minor3_emod7`, `r13_rank2_49_finrank_le_two` ($\operatorname{rank}_{\mathbb{F}_7}(\mathrm{J49}) \le 2$).
5. **Case $r = 12$ $O(49)$ invariance, `Leg49`, and `Rank2_49` (Note 80 §2.3 Case $r = 12$):**
   - `r12_forces_global_rank13`, `r12_exists_pivot13_extension` (exhibits $p_{13}$ completing a 12-pivot $P$ to a 13-pivot $P_{13}$);
   - `r12_schur_sylvester_identity`: exact integer two-stage Schur identity $\det(M_P)\,\mathrm{schurEntry}_{13}(x, y) = \det(M_{P_{13}})\,\mathrm{schurEntry}_{12}(x, y) - \mathrm{schurEntry}_{12}(x, p_{13})\,\mathrm{schurEntry}_{12}(p_{13}, y)$;
   - `r12_border_dvd_seven` and `r12_schur_mod49_invariance` (bridging to `Z2D1Reduction.mod49_invariance_step`): whenever $7 \mid \mathrm{schurEntry}_{12}(x, x)$ and $7 \mid \mathrm{schurEntry}_{12}(y, y)$, $(\mathrm{J49}_{12}(x, y) : \mathrm{ZMod}\;7) = \lambda\,(\mathrm{J49}_{13}(x, y) : \mathrm{ZMod}\;7)$ for a single nonzero scalar $\lambda = \det(M_P)\det(M_{P_{13}})^{-1} \in \mathbb{F}_7^\times$;
   - `r12_leg49_schur_det_qr7`, `r12_rank2_49_minor3_zero_mod7`, `r12_submatrix_schurEntry12_dvd_seven`, `r12_submatrix_leg49`, `r12_submatrix_rank2_49`.
   - `Val7_Odd` is intentionally **not** asserted at $r = 12$, matching Note 80 §2.4 (the rank-13 pivot shift is $O(49)$, not $O(343)$).

---

## 3. Repository Module Map and Independent Audit (`ConwayLattice/`)

All 9 modules live under `ConwayLattice/ConwayLattice/` (Lean `v4.33.1`, Mathlib rev `0df444a360eaa60ab8c11dca51a86af692955474`), with `ConwayLattice.R13` as the umbrella import. `ConwayLattice/ConwayLattice.lean` and `GrandClassificationOrder11.lean` are unchanged so the dual-kernel Stage 3 graph is unaffected.

| Module (`ConwayLattice/ConwayLattice/`) | Milestone | Public Decls | Choice-Free | Classical | SHA-256 |
|---|---|---:|---:|---:|---|
| `QuadraticGaussSumSign.lean` | M6 | 4 | 0 | 4 | `4d90cd264c7afd33c65fee48058d568dc97275de7d62d0e984b0a0f1c1f586d2` |
| `EvenOrthSublattice.lean` | M5 | 8 | 0 | 8 | `190cc1afb1246dc93747935aadc2f5fed20d7c3a9e827d7f32006fa3111dfdac` |
| `DiscriminantGroupMilgram.lean` | M3–M4 | 36 | 0 | 36 | `961e33774e7c651e730575b70c2b74ce75d90b467cd4c31375256faa72d7a0a5` |
| `VanDerBlij.lean` | M7 | 8 | 0 | 8 | `1174c2e6b6e9e7b37a51f5b7e4f8fcf38ea42cd41119c244a902ea584f0495c3` |
| `R13Oddity.lean` | M1 | 26 | 10 | 16 | `a1b05808921304fe90ac06207832a49fd0e43e9ccaf3baab9fa5beaf8c1c4c6d` |
| `R13QuadSumF7.lean` | M2 | 3 | 0 | 3 | `2f52cf6b2626c2cbd33844af6e48b4ebc8e3138c72568eb87063cdf072de7cc9` |
| `R13Bridge.lean` | M8 | 42 | 3 | 39 | `57a8be529e6fb6fa73e34ab7cbf857e821e90515910cdd72256c8f879fa93c4c` |
| `R13Downstream.lean` | M9 | 39 | 1 | 38 | `8b1cd352e5fe363eaaa217c2d95eb242e4c960aa9c5b890fa9fa549bc76d14c4` |
| `R13.lean` | Umbrella | 0 | 0 | 0 | `d8a3e0bb4bdfdb28f4a4783166884eb0df0a2d51fa199e13e89a39f2a5ffda23` |
| **Total** | **M1–M9** | **166** | **14** | **152** | Audited **`PASS`** (0 forbidden axioms, 0 warnings) |

**Reproducible sequential verification command (from inside `ConwayLattice/`):**
```bash
for M in QuadraticGaussSumSign EvenOrthSublattice DiscriminantGroupMilgram VanDerBlij \
         R13Oddity R13QuadSumF7 R13Bridge R13Downstream R13; do
  nice -n 10 lake env lean -M3072 -j1 -R . \
    -o ".lake/build/lib/lean/ConwayLattice/${M}.olean" \
    "ConwayLattice/${M}.lean"
done
```
Full isolated-build audit logs, static anti-cheat scan, anti-shadowing `rfl` checks, and 166-declaration `#print axioms` sweep are recorded in `scratch/trackA_m9_promote_20261203/audit/AUDIT_REPORT.md` (verdict: **`PASS`**).

---

## 4. Upstream Mathlib4 4-PR Stack (`antoniomachuca/mathlib4`)

Because none of `GaussSum` via `jacobiTheta`, `IntOrthSublattice`, `Milgram`, or `VanDerBlij` existed in `leanprover-community/mathlib4` `master` (checked 2026-12-03 against `8b31bd71`, `leanprover/lean4:v4.37.0-rc2` on an ephemeral GCP `c3-standard-8` VM, deleted immediately after verification), `M6`, `M5`, `M3–M4`, and `M7` were ported to `v4.37.0-rc2` and staged as 4 independent/stacked branches on **`antoniomachuca/mathlib4` only** (zero PRs auto-opened on `leanprover-community/mathlib4`, complying with Mathlib's AI policy requiring human review, submission, and explicit AI disclosure).

Only minor `v4.37.0-rc2` API/deprecation updates were needed relative to `v4.33.1` (`if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`, `Matrix.toLin'` / `LinearMap.det_toLin'` → `Matrix.mulVecLin` / `Matrix.det_mulVecLin`, `Complex.exp_nat_mul` → `Complex.exp_natCast_mul`, and `Int.not_even_iff_odd.mpr` after `push Not` in `VanDerBlij.lean`).

| Branch (`antoniomachuca/mathlib4`) | Commit | Target Path(s) | Lines | Max Col | CI Checks (`v4.37.0-rc2`) | SHA-256 (ported `.lean`) |
|---|---|---|---:|---:|---|---|
| `pr1-quadratic-gauss-sum-sign` | `a8320802` (+1) | `Mathlib/NumberTheory/ModularForms/JacobiTheta/GaussSum.lean` (+ `Mathlib.lean`) | 592 | 100 | `mk_all --check`, `lake build`, `lint-style` (`0`), `runLinter` (`passed`) | `4d90cd264c7afd33c65fee48058d568dc97275de7d62d0e984b0a0f1c1f586d2` |
| `pr2-even-orth-sublattice` | `c60586d8` (+1) | `Mathlib/LinearAlgebra/QuadraticForm/IntOrthSublattice.lean` (+ `Mathlib.lean`) | 334 | 99 | `mk_all --check`, `lake build`, `lint-style` (`0`), `runLinter` (`passed`) | `52e8a5e8dbdb04a7a7aafbaefa46287864f555ac39c848aa3c50867ac9094f93` |
| `pr3-milgram` | `ddd60fa4` (+3, over PR 1 + PR 2) | `Mathlib/LinearAlgebra/BilinearForm/Milgram.lean` (+ `Mathlib.lean`) | 909 | 100 | `mk_all --check`, `lake build`, `lint-style` (`0`), `runLinter` (`passed`) | `3618d312168dece953f1a2f5f78883c38ba9e907c04127f1d430ac2087b78113` |
| `pr4-van-der-blij` | `c266cc10` (+4, over PR 3) | `Mathlib/LinearAlgebra/BilinearForm/VanDerBlij.lean`, `MathlibTest/LinearAlgebra/BilinearForm/Milgram.lean` (+ `Mathlib.lean`) | 583 + 389 | 99 / 100 | `mk_all --check`, `lake build`, `lint-style` (`0`), `runLinter` (`passed`) | `f82018b9d4f8aab02c9b77241095e3e5951a1927259428ba7133e48091515b15` / `0252db58dc942ebb7675db408742f2f6823cd82278738dba36f766312e0a9926` |

All 69 declarations across the 4 Mathlib modules and `MathlibTest` were verified on `v4.37.0-rc2` to depend solely on `[propext, Classical.choice, Quot.sound]`. Local archive of ported sources, per-branch logs, axiom sweep, and `SHA256SUMS`: `scratch/mathlib_pr_milgram_20261203/v437_port/`.

---

## 5. Honest Scope Boundaries and Open Work

1. **Cleared-denominator vs. Hensel C++ representation:** `schurEntry` / `J49` (and `schurEntry12` / `J49_12`) clear the 7-adic unit denominator $\det(M_P)$ over $\mathbb{Z}$ rather than dividing by it in $\mathbb{Z}/49\mathbb{Z}$ or $\mathbb{Z}/343\mathbb{Z}$. Because $\det(M_P)$ is a 7-adic unit (and at $r = 13$ a nonzero square mod 7), all `Leg49`, `Rank2_49`, `Val7_Odd`, and $O(49)$ invariance predicates are algebraically equivalent; however, verifying that the C++ Hensel iteration (`X_1 = X_0(2I - B_PP X_0) mod 49`, `X_2 mod 343`) matches $\operatorname{adj}(M_P)\det(M_P)^{-1}$ remains a code-level audit item outside Lean.
2. **Search exhaustion stays outside Lean:** Proving all combinatorial (`Conway/Z2D1Reduction.lean`, `Conway/Z2R00CombCuts.lean`) and 7-adic (`ConwayLattice/ConwayLattice/R13*.lean`) pruning rules in Lean satisfies the mathematical-derivation requirement of Criterion 3 (`AGENTS.md` §2). It does **not** certify the exhaustive C++ search over the 2,848 `r00` blocks; `r00` and `hZ2` remain **PENDING** until Run 1 and Run 2 complete and cross-check across all 2,848 blocks (at which point `r00` would reach **COMPUTATIONALLY VERIFIED**, not formal **PROVED**).
