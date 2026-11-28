/-
  ConwayLattice/Order2Frame.lean

  Integrated from Batch 4 Directions 14 & 15 (section 8 unlocked by user, 2026-11-28):
  the rank-22 odd eigenlattice `N = im_ℤ M'` of any `Matrix99.Z2Quotient.QuotientSystem Q S`,
  exact duality `N* = L = ker_ℤ(C + 4I)` under `B(v, w) = (v · w) / 7`, the biplane-polarity
  lemma `no_polarity_le_one` (closing the tight `t = 7` step of Theorem B `min N* ≥ 8/7`),
  the bridged characteristic-vector norm congruence `B(w, w) ≡ 2 (mod 8)` directly on
  `QuotientSystem Q S`, and the choice-free mod-7 / rank-2 gluing / `d = 2` kernels.

  Check (inside `ConwayLattice/`):
    nice -n 10 lake env lean -M2560 -j1 ConwayLattice/Order2Frame.lean

  Scope & honesty:
  * Parts 1–2 and `char_norm_sys_mod8` are bridged DIRECTLY to `Matrix99.Z2Quotient.QuotientSystem`.
  * `no_polarity_le_one` formalizes the tight `t = 7` core of Theorem B; the graph-level
    reduction `‖w‖² ≤ 7 → 2-(7,4,2) polarity` is a paper proof in Dir 14 `STEP_1.md` (not formalized).
  * Passing from `B(w, w) ≡ 2 (mod 8)` to `d = 2` and `K₂ = √7 ℤ²` uses van der Blij's lemma and
    the Conway–Sloane oddity formula (cited, not formalized); Borcherds' 156-lattice classification
    is NOT formalized here.  `hZ2` and `r00` remain PENDING.
  * Does NOT rely on `proofs/borcherds_lattices/audit_report.md` (discredited; true rank is 22).

  Status: PROVED (classical) for Mathlib theorems (`[propext, Classical.choice, Quot.sound]`),
  and PROVED (choice-free) for the finite arithmetic kernels in Part 5; see `#print axioms` below.
-/
import Conway.Z2QuotientSpectrum
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

namespace ConwayLattice
namespace Order2Frame

open Matrix
open Matrix99.Z2Quotient (QuotientSystem g G sumI)
open Matrix99.Z2QuotientSpectrum (gram sys_So system_S sys_Srange sys_link sys_Qdiag)

private lemma sys_Ssymm {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (o o' : Fin 42) : S o o' = S o' o :=
  h.2.2.2.2.2.2.2.1 o o'

/-! ## Part 1. Abstract block algebra (`M'² = 7 M'`) -/

section Algebra

variable {m o : Type*} [Fintype m] [Fintype o] [DecidableEq m] [DecidableEq o]

/-- The odd-quotient matrix `C = [[-I, g], [gᵀ, S]]`. -/
def Cmat (gm : Matrix m o ℤ) (Sm : Matrix o o ℤ) : Matrix (m ⊕ o) (m ⊕ o) ℤ :=
  fromBlocks (-1) gm gmᵀ Sm

/-- `M' = 3I - C`, written blockwise. -/
def Mp (gm : Matrix m o ℤ) (Sm : Matrix o o ℤ) : Matrix (m ⊕ o) (m ⊕ o) ℤ :=
  fromBlocks ((4 : ℤ) • 1) (-gm) (-gmᵀ) ((3 : ℤ) • 1 - Sm)

theorem Mp_add_Cmat (gm : Matrix m o ℤ) (Sm : Matrix o o ℤ) :
    Mp gm Sm + Cmat gm Sm = (3 : ℤ) • 1 := by
  unfold Mp Cmat
  rw [fromBlocks_add, ← fromBlocks_one, fromBlocks_smul]
  congr 1 <;> first | module | (simp; done) | simp

theorem Mp_symm (gm : Matrix m o ℤ) (Sm : Matrix o o ℤ) (hS : Smᵀ = Sm) :
    (Mp gm Sm)ᵀ = Mp gm Sm := by
  unfold Mp
  rw [fromBlocks_transpose]
  simp [hS, transpose_sub, transpose_smul]

theorem gS_zero (gm : Matrix m o ℤ) (Sm : Matrix o o ℤ) (hS : Smᵀ = Sm) (hSg : Sm * gmᵀ = 0) :
    gm * Sm = 0 := by
  have h := congrArg transpose hSg
  rwa [transpose_mul, transpose_transpose, hS, transpose_zero] at h

/-- `M'² = 7 M'` from `(gram)`, `(So)`, symmetry and `(S)`. -/
theorem Mp_sq (gm : Matrix m o ℤ) (Sm : Matrix o o ℤ)
    (hgg : gm * gmᵀ = (12 : ℤ) • 1) (hSg : Sm * gmᵀ = 0) (hS : Smᵀ = Sm)
    (hSS : Sm * Sm + Sm = (12 : ℤ) • 1 - gmᵀ * gm) :
    Mp gm Sm * Mp gm Sm = (7 : ℤ) • Mp gm Sm := by
  have hgS := gS_zero gm Sm hS hSg
  have hSS' : Sm * Sm = (12 : ℤ) • 1 - gmᵀ * gm - Sm := eq_sub_of_add_eq hSS
  unfold Mp
  rw [fromBlocks_multiply, fromBlocks_smul]
  congr 1 <;>
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, Matrix.mul_sub, Matrix.sub_mul, smul_smul, hgg, hgS, hSg, hSS',
      smul_zero, neg_zero, sub_zero, zero_sub] <;>
    module

/-- Gram matrix of the 49 frame vectors (columns of `M'`) under `B = (·)/7` is `M'` itself. -/
theorem frame_gram (gm : Matrix m o ℤ) (Sm : Matrix o o ℤ)
    (hgg : gm * gmᵀ = (12 : ℤ) • 1) (hSg : Sm * gmᵀ = 0) (hS : Smᵀ = Sm)
    (hSS : Sm * Sm + Sm = (12 : ℤ) • 1 - gmᵀ * gm) :
    (Mp gm Sm)ᵀ * Mp gm Sm = (7 : ℤ) • Mp gm Sm := by
  rw [Mp_symm gm Sm hS, Mp_sq gm Sm hgg hSg hS hSS]

end Algebra

/-! ## Part 2. Duality `N* = L` under `B = (·)/7` -/

section Duality

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `L ⊆ N*`: for `w` with `P w = 7 w` and `P` symmetric, `B(w, P z) = w · z ∈ ℤ`. -/
theorem dot_image_of_eig (P : Matrix n n ℤ) (hP : Pᵀ = P) (w : n → ℤ)
    (hw : P *ᵥ w = (7 : ℤ) • w) (z : n → ℤ) :
    w ⬝ᵥ (P *ᵥ z) = 7 * (w ⬝ᵥ z) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP, hw, smul_dotProduct, smul_eq_mul]

/-- `N ⊆ L`: `P (P z) = 7 (P z)` when `P² = 7 P`. -/
theorem image_in_eig (P : Matrix n n ℤ) (hP2 : P * P = (7 : ℤ) • P) (z : n → ℤ) :
    P *ᵥ (P *ᵥ z) = (7 : ℤ) • (P *ᵥ z) := by
  rw [mulVec_mulVec, hP2, smul_mulVec]

/-- `7 L ⊆ N`: `7 w = P w`. -/
theorem seven_eig_in_image (P : Matrix n n ℤ) (w : n → ℤ) (hw : P *ᵥ w = (7 : ℤ) • w) :
    ∃ z, P *ᵥ z = (7 : ℤ) • w := ⟨w, hw⟩

/-- `N* ⊆ L`: a rational vector of the `7`-eigenspace of `P` that pairs integrally (under
    `B = (·)/7`) with every column of `P` is an integer vector. -/
theorem dual_integral (P : Matrix n n ℤ) (hP : Pᵀ = P) (x : n → ℚ)
    (hx : (P.map (Int.cast : ℤ → ℚ)) *ᵥ x = (7 : ℚ) • x)
    (hint : ∀ j, ∃ k : ℤ, x ⬝ᵥ ((P.map (Int.cast : ℤ → ℚ)) *ᵥ Pi.single j 1) = 7 * k) :
    ∀ j, ∃ k : ℤ, x j = k := by
  intro j
  obtain ⟨k, hk⟩ := hint j
  refine ⟨k, ?_⟩
  have hPq : (P.map (Int.cast : ℤ → ℚ))ᵀ = P.map (Int.cast : ℤ → ℚ) := by
    rw [← transpose_map, hP]
  rw [dotProduct_mulVec, ← mulVec_transpose, hPq, hx, smul_dotProduct, dotProduct_single,
    mul_one, smul_eq_mul] at hk
  linarith

end Duality

/-! ## Part 3. Direct bridge from `Matrix99.Z2Quotient.QuotientSystem` -/

private lemma sumI_eq_finset_sum {n : ℕ} (f : Fin n → ℤ) :
    sumI f = ∑ i : Fin n, f i := by
  unfold sumI
  rw [Fin.sum_univ_def]

/-- The fixed `7 × 42` incidence-sign matrix `g` as a Mathlib `Matrix`. -/
def gMat : Matrix (Fin 7) (Fin 42) ℤ := Matrix.of g

/-- The `42 × 42` odd quotient matrix `S` as a Mathlib `Matrix`. -/
def SMat (S : Fin 42 → Fin 42 → ℤ) : Matrix (Fin 42) (Fin 42) ℤ := Matrix.of S

/-- The `49 × 49` frame operator `M' = 3 I - C` of a `QuotientSystem`. -/
def Mp_sys (S : Fin 42 → Fin 42 → ℤ) : Matrix (Fin 7 ⊕ Fin 42) (Fin 7 ⊕ Fin 42) ℤ :=
  Mp gMat (SMat S)

theorem gMat_mul_transpose : gMat * gMatᵀ = (12 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have h := gram i j
  rw [sumI_eq_finset_sum] at h
  simp only [gMat, Matrix.of_apply, Matrix.transpose_apply]
  rw [h]
  split_ifs <;> ring

theorem gMat_transpose_mul (o o' : Fin 42) : (gMatᵀ * gMat) o o' = G o o' := by
  rw [Matrix.mul_apply]
  have h : G o o' = sumI (fun i : Fin 7 => g i o * g i o') := rfl
  rw [h, sumI_eq_finset_sum]
  simp [gMat]

theorem SMat_symm {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : (SMat S)ᵀ = SMat S := by
  ext i j
  simp [SMat, sys_Ssymm h j i]

theorem SMat_mul_gMat_transpose {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : SMat S * gMatᵀ = 0 := by
  ext o i
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hSo := sys_So h o i
  rw [sumI_eq_finset_sum] at hSo
  simp only [SMat, gMat, Matrix.of_apply, Matrix.transpose_apply]
  have hcomm : ∑ w : Fin 42, S o w * g i w = ∑ w : Fin 42, g i w * S o w :=
    Finset.sum_congr rfl (fun w _ => mul_comm _ _)
  rw [hcomm, hSo]

theorem SMat_sq {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) :
    SMat S * SMat S + SMat S = (12 : ℤ) • (1 : Matrix (Fin 42) (Fin 42) ℤ) - gMatᵀ * gMat := by
  ext o o'
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    gMat_transpose_mul o o']
  have hS := system_S h o o'
  rw [sumI_eq_finset_sum] at hS
  simp only [SMat, Matrix.of_apply, smul_eq_mul]
  rw [hS]
  split_ifs <;> ring

/-- **Rank-22 tight-frame identity on any `QuotientSystem Q S`**: `M'² = 7 M'`. -/
theorem Mp_sys_sq {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) :
    Mp_sys S * Mp_sys S = (7 : ℤ) • Mp_sys S :=
  Mp_sq gMat (SMat S) gMat_mul_transpose (SMat_mul_gMat_transpose h) (SMat_symm h) (SMat_sq h)

/-- **Frame Gram identity on any `QuotientSystem Q S`**: `M'ᵀ M' = 7 M'`. -/
theorem frame_gram_sys {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) :
    (Mp_sys S)ᵀ * Mp_sys S = (7 : ℤ) • Mp_sys S :=
  frame_gram gMat (SMat S) gMat_mul_transpose (SMat_mul_gMat_transpose h) (SMat_symm h) (SMat_sq h)

/-- **Exact duality `N* = L` on any `QuotientSystem Q S`**:
    `N = im_ℤ(Mp_sys S) ⊆ L = ker_ℤ(Mp_sys S - 7I)`, `7 L ⊆ N`, and under `B(v,w) = (v·w)/7`
    the dual lattice `N*` equals `L` (`dot_image_of_eig` + `dual_integral`). -/
theorem dual_eq_eig_sys {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) :
    (∀ z : Fin 7 ⊕ Fin 42 → ℤ, Mp_sys S *ᵥ (Mp_sys S *ᵥ z) = (7 : ℤ) • (Mp_sys S *ᵥ z)) ∧
    (∀ w : Fin 7 ⊕ Fin 42 → ℤ, Mp_sys S *ᵥ w = (7 : ℤ) • w →
      ∀ z, w ⬝ᵥ (Mp_sys S *ᵥ z) = 7 * (w ⬝ᵥ z)) ∧
    (∀ x : Fin 7 ⊕ Fin 42 → ℚ,
      ((Mp_sys S).map (Int.cast : ℤ → ℚ)) *ᵥ x = (7 : ℚ) • x →
      (∀ j, ∃ k : ℤ, x ⬝ᵥ (((Mp_sys S).map (Int.cast : ℤ → ℚ)) *ᵥ Pi.single j 1) = 7 * k) →
      ∀ j, ∃ k : ℤ, x j = k) :=
  ⟨image_in_eig (Mp_sys S) (Mp_sys_sq h),
   dot_image_of_eig (Mp_sys S) (Mp_symm gMat (SMat S) (SMat_symm h)),
   dual_integral (Mp_sys S) (Mp_symm gMat (SMat S) (SMat_symm h))⟩

/-- Bridged characteristic-vector mod-8 congruence directly on `QuotientSystem Q S`:
    with `w = M' v₀` (`v₀ = (0⁷, 1⁴²)`), `B(w, w) = 126 - ∑ o, ∑ o', S o o' ≡ 2 (mod 8)`. -/
theorem char_norm_sys_mod8 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) :
    (126 - ∑ o : Fin 42, ∑ o' : Fin 42, S o o') % 8 = 2 := by
  -- 1. Each row sum s(o) = ∑ o', S o o' is even, since ∑ o', (S o o')² = 10 and S o o' ∈ {-1,0,1}
  have hrow_even : ∀ o : Fin 42, (∑ o' : Fin 42, S o o') % 2 = 0 := by
    intro o
    have hdiag := system_S h o o
    rw [if_pos rfl, sumI_eq_finset_sum] at hdiag
    have hG2 : G o o = 2 := Matrix99.Z2QuotientSpectrum.G_diag o
    have hS0 : S o o = 0 := Matrix99.Z2QuotientSpectrum.S_diag_zero h o
    have hsq10 : ∑ o' : Fin 42, S o o' * S o o' = 10 := by
      have hsym : ∑ o' : Fin 42, S o o' * S o' o = ∑ o' : Fin 42, S o o' * S o o' :=
        Finset.sum_congr rfl (fun o' _ => by rw [sys_Ssymm h o' o])
      rw [hsym, hS0, hG2] at hdiag
      omega
    have hmod2 : (∑ o' : Fin 42, S o o') % 2 = (∑ o' : Fin 42, S o o' * S o o') % 2 := by
      have hsub : (∑ o' : Fin 42, (S o o' * S o o' - S o o')) % 2 = 0 := by
        have hall : ∀ o' ∈ (Finset.univ : Finset (Fin 42)),
            (2 : ℤ) ∣ (S o o' * S o o' - S o o') := by
          intro o' _
          rcases sys_Srange h o o' with hr | hr | hr <;> rw [hr] <;> decide
        exact Int.emod_eq_zero_of_dvd (Finset.dvd_sum hall)
      rw [Finset.sum_sub_distrib] at hsub
      omega
    rw [hmod2, hsq10]
    decide
  -- 2. For even s, s² ≡ 2s (mod 8), so ∑ s(o)² ≡ 2 ∑ s(o) (mod 8)
  have hsq_mod8 : (∑ o : Fin 42, (∑ o' : Fin 42, S o o') * (∑ o' : Fin 42, S o o')) % 8 =
      (2 * ∑ o : Fin 42, ∑ o' : Fin 42, S o o') % 8 := by
    have hdiv : (8 : ℤ) ∣ ∑ o : Fin 42,
        ((∑ o' : Fin 42, S o o') * (∑ o' : Fin 42, S o o') - 2 * (∑ o' : Fin 42, S o o')) := by
      apply Finset.dvd_sum
      intro o _
      have hev := hrow_even o
      obtain ⟨k, hk⟩ : ∃ k : ℤ, ∑ o' : Fin 42, S o o' = 2 * k := ⟨(∑ o' : Fin 42, S o o') / 2, by omega⟩
      rw [hk]
      have h2k : (2 * k) * (2 * k) - 2 * (2 * k) = 4 * (k * (k - 1)) := by ring
      rw [h2k]
      have hpar : (2 : ℤ) ∣ k * (k - 1) := by
        rcases Int.emod_two_eq_zero_or_one k with h0 | h1
        · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h0) _
        · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _
      obtain ⟨t, ht⟩ := hpar
      exact ⟨t, by rw [ht]; ring⟩
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hdiv
    have h0 := Int.emod_eq_zero_of_dvd hdiv
    omega
  -- 3. Sum (S) over all (o, o'): ∑_o s(o)² + ∑_o s(o) = 504 - ∑_{o,o'} G o o'
  have hsumS :
      (∑ o : Fin 42, (∑ o' : Fin 42, S o o') * (∑ o' : Fin 42, S o o')) +
      (∑ o : Fin 42, ∑ o' : Fin 42, S o o') =
      504 - ∑ o : Fin 42, ∑ o' : Fin 42, G o o' := by
    have h1 : ∀ o o' : Fin 42,
        (∑ w : Fin 42, S o w * S w o') + S o o' = (if o = o' then (12 : ℤ) else 0) - G o o' := by
      intro o o'
      have hs := system_S h o o'
      rwa [sumI_eq_finset_sum] at hs
    have h2 : ∑ o : Fin 42, ∑ o' : Fin 42, ((∑ w : Fin 42, S o w * S w o') + S o o') =
        ∑ o : Fin 42, ∑ o' : Fin 42, ((if o = o' then (12 : ℤ) else 0) - G o o') :=
      Finset.sum_congr rfl (fun o _ => Finset.sum_congr rfl (fun o' _ => h1 o o'))
    have hLHS : ∑ o : Fin 42, ∑ o' : Fin 42, ∑ w : Fin 42, S o w * S w o' =
        ∑ w : Fin 42, (∑ o : Fin 42, S w o) * (∑ o' : Fin 42, S w o') := by
      calc ∑ o : Fin 42, ∑ o' : Fin 42, ∑ w : Fin 42, S o w * S w o'
          = ∑ o : Fin 42, ∑ w : Fin 42, ∑ o' : Fin 42, S o w * S w o' :=
            Finset.sum_congr rfl (fun o _ => Finset.sum_comm)
        _ = ∑ w : Fin 42, ∑ o : Fin 42, ∑ o' : Fin 42, S o w * S w o' := Finset.sum_comm
        _ = ∑ w : Fin 42, ∑ o : Fin 42, S w o * (∑ o' : Fin 42, S w o') := by
            refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun o _ => ?_))
            rw [← Finset.mul_sum, sys_Ssymm h o w]
        _ = ∑ w : Fin 42, (∑ o : Fin 42, S w o) * (∑ o' : Fin 42, S w o') :=
            Finset.sum_congr rfl (fun w _ => (Finset.sum_mul ..).symm)
    have hRHS : ∑ o : Fin 42, ∑ o' : Fin 42, (if o = o' then (12 : ℤ) else 0) = 504 := by
      simp
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2
    rw [hLHS, hRHS] at h2
    exact h2
  -- 4. Compute γ = ∑_{o,o'} G o o' = 364 directly in the kernel!
  have hgamma : (∑ o : Fin 42, ∑ o' : Fin 42, G o o') % 8 = 4 := by
    have hval : ((List.finRange 42).map (fun o => ((List.finRange 42).map (fun o' => G o o')).sum)).sum % 8 = 4 := by
      decide +kernel
    simpa [Fin.sum_univ_def] using hval
  omega

/-! ## Part 4. Polarity lemma for the 2-(7,4,2) biplane (tight `t = 7` core of Theorem B) -/

/-- No symmetric 0/1 matrix `A` on `Fin 7` with row sums 4, all off-diagonal entries of `A²`
    equal to 2, and at most one diagonal 1.  (`A x x' = [x ~ σ x']` in Theorem B.) -/
theorem no_polarity_le_one (A : Fin 7 → Fin 7 → Bool)
    (hsym : ∀ i j, A i j = A j i)
    (hrow : ∀ i, (Finset.univ.filter (fun j => A i j)).card = 4)
    (hcod : ∀ i j, i ≠ j → (Finset.univ.filter (fun k => A i k ∧ A k j)).card = 2)
    (hdiag : (Finset.univ.filter (fun i => A i i)).card ≤ 1) : False := by
  by_cases hd : ∃ x0, A x0 x0 = true
  · obtain ⟨x0, hx0⟩ := hd
    have hdi : ∀ i, i ≠ x0 → A i i = false := by
      intro i hi
      by_contra h
      have h' : A i i = true := by simpa using h
      have hsub : ({i, x0} : Finset (Fin 7)) ⊆ Finset.univ.filter (fun i => A i i) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp [h', hx0]
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hi] at this
      omega
    set R := Finset.univ.filter (fun j => A x0 j) with hR
    have hx0R : x0 ∈ R := by simp [hR, hx0]
    have hR'card : (R.erase x0).card = 3 := by
      rw [Finset.card_erase_of_mem hx0R, hR, hrow]
    obtain ⟨a, b, c, hab, hac, hbc, hR'⟩ := Finset.card_eq_three.mp hR'card
    have memR' : ∀ k, k ∈ R.erase x0 ↔ k ≠ x0 ∧ A x0 k = true := by
      intro k; simp [hR]
    have helper : ∀ y u v : Fin 7, y ≠ u → y ≠ v → u ≠ v → R.erase x0 = {y, u, v} →
        (if A u y then 1 else 0) + (if A v y then 1 else 0) = 1 := by
      intro y u v hyu hyv huv hset
      have hy : y ∈ R.erase x0 := by rw [hset]; simp
      have hu : u ∈ R.erase x0 := by rw [hset]; simp
      have hv : v ∈ R.erase x0 := by rw [hset]; simp
      obtain ⟨hyx, hAy⟩ := (memR' y).1 hy
      obtain ⟨hux, hAu⟩ := (memR' u).1 hu
      obtain ⟨hvx, hAv⟩ := (memR' v).1 hv
      have hyy : A y y = false := hdi y hyx
      have hF : Finset.univ.filter (fun k => A x0 k ∧ A k y) =
          insert x0 (({u, v} : Finset (Fin 7)).filter (fun k => A k y)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hk : k = x0
          · exact Or.inl hk
          · right
            have hkR : k ∈ R.erase x0 := (memR' k).2 ⟨hk, h1⟩
            rw [hset] at hkR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hkR
            rcases hkR with rfl | rfl | rfl
            · rw [hyy] at h2; exact absurd h2 (by simp)
            · exact ⟨Or.inl rfl, h2⟩
            · exact ⟨Or.inr rfl, h2⟩
        · rintro (rfl | ⟨rfl | rfl, h2⟩)
          · exact ⟨hx0, hAy⟩
          · exact ⟨hAu, h2⟩
          · exact ⟨hAv, h2⟩
      have hc := hcod x0 y (Ne.symm hyx)
      rw [hF] at hc
      have hx0n : x0 ∉ ({u, v} : Finset (Fin 7)).filter (fun k => A k y) := by
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_and]
        rintro (h | h) <;> [exact absurd h.symm hux; exact absurd h.symm hvx]
      rw [Finset.card_insert_of_notMem hx0n] at hc
      have hc' : (({u, v} : Finset (Fin 7)).filter (fun k => A k y)).card = 1 := by omega
      rw [Finset.filter_insert, Finset.filter_singleton] at hc'
      cases h1 : A u y <;> cases h2 : A v y <;> simp_all
    have e1 := helper a b c hab hac hbc hR'
    have e2 := helper b a c (Ne.symm hab) hbc hac (by rw [hR']; ext; simp; tauto)
    have e3 := helper c a b (Ne.symm hac) (Ne.symm hbc) hab (by rw [hR']; ext; simp; tauto)
    rw [hsym b a, hsym c a] at e1
    rw [hsym c b] at e2
    cases h1 : A a b <;> cases h2 : A a c <;> cases h3 : A b c <;> simp_all
  · have hd0 : ∀ i, A i i = false := by
      intro i; by_contra h; exact hd ⟨i, by simpa using h⟩
    set R := Finset.univ.filter (fun j => A 0 j) with hR
    have h0R : (0 : Fin 7) ∉ R := by simp [hR, hd0]
    have hlt : (insert 0 R).card < (Finset.univ : Finset (Fin 7)).card := by
      rw [Finset.card_insert_of_notMem h0R, hR, hrow]; simp
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hj0 : j ≠ 0 := by intro h; apply hj; simp [h]
    have hA0j : A 0 j = false := by
      by_contra h; apply hj; simp [hR, by simpa using h]
    have hjR : j ∉ insert 0 R := hj
    have hXcard : (Finset.univ \ insert j (insert 0 R)).card = 1 := by
      rw [Finset.card_univ_diff, Finset.card_insert_of_notMem hjR,
        Finset.card_insert_of_notMem h0R, hR, hrow]; simp
    have hsub : Finset.univ.filter (fun k => A j k) ⊆
        Finset.univ.filter (fun k => A 0 k ∧ A k j) ∪ (Finset.univ \ insert j (insert 0 R)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, hR, not_or]
      by_cases h0k : A 0 k = true
      · exact Or.inl ⟨h0k, by rw [hsym]; exact hk⟩
      · right
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; rw [hd0] at hk; exact absurd hk (by simp)
        · rintro rfl; rw [hsym, hA0j] at hk; exact absurd hk (by simp)
        · simpa using h0k
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hrow, hcod 0 j (Ne.symm hj0), hXcard] at this
    omega

/-! ## Part 5. Choice-free arithmetic kernels of Theorem R (`d = 2`, `K₂ = √7 ℤ²`) -/

def ternIso (a b c : Nat) : Bool :=
  (List.range 7).any fun x => (List.range 7).any fun y => (List.range 7).any fun z =>
    (x != 0 || y != 0 || z != 0) && (a * (x * x) + b * (y * y) + c * (z * z)) % 7 == 0

def isSq7 (t : Nat) : Bool := (List.range 7).any fun x => (x * x) % 7 == t % 7

theorem ternary_isotropic_mod7 :
    ((List.range 7).all fun a => (List.range 7).all fun b => (List.range 7).all fun c =>
      a == 0 || b == 0 || c == 0 || ternIso a b c) = true := by decide

theorem binary_det7_list :
    ((List.range 4).all fun a => (List.range 2).all fun b => (List.range 9).all fun c =>
      !(2 * b ≤ a && a ≤ c && a * c == 7 + b * b) ||
        ((a, b, c) == (1, 0, 7) || (a, b, c) == (2, 1, 4))) = true := by decide

theorem disc214_squares : ∀ x y : Fin 7,
    isSq7 (4 * (x.val * x.val) + 5 * (x.val * y.val) + 2 * (y.val * y.val)) = true := by decide

theorem glue_norm_ge_two (v w : Nat) (hv : 8 ≤ v) (hint : (v + w) % 7 = 0) : 14 ≤ v + w := by
  omega

theorem root_ab_bound (v s : Nat) (h : v + s = 14) (hv : 8 ≤ v) : s ≤ 6 := by omega

theorem two_squares_le6 :
    ((List.range 4).all fun a => (List.range 4).all fun b =>
      !(a * a + b * b ≤ 6) ||
        [0, 1, 2, 4, 5].contains (a * a + b * b)) = true := by decide

theorem no_root_in_K (x y : Nat) : 49 * (x * x + y * y) ≠ 14 := by omega

theorem d_eq_two (k e : Nat) (he : e ≤ 1) (ht : (22 + 6 * k + 4 * e) % 8 = 2) :
    k % 2 = 0 ∧ ¬ ((k / 2 + e) % 2 = 0) :=
  ⟨by omega, fun h => by omega⟩

end Order2Frame
end ConwayLattice

#print axioms ConwayLattice.Order2Frame.Mp_sys_sq
#print axioms ConwayLattice.Order2Frame.frame_gram_sys
#print axioms ConwayLattice.Order2Frame.dual_eq_eig_sys
#print axioms ConwayLattice.Order2Frame.char_norm_sys_mod8
#print axioms ConwayLattice.Order2Frame.no_polarity_le_one
#print axioms ConwayLattice.Order2Frame.ternary_isotropic_mod7
#print axioms ConwayLattice.Order2Frame.binary_det7_list
#print axioms ConwayLattice.Order2Frame.disc214_squares
#print axioms ConwayLattice.Order2Frame.glue_norm_ge_two
#print axioms ConwayLattice.Order2Frame.root_ab_bound
#print axioms ConwayLattice.Order2Frame.two_squares_le6
#print axioms ConwayLattice.Order2Frame.no_root_in_K
#print axioms ConwayLattice.Order2Frame.d_eq_two
