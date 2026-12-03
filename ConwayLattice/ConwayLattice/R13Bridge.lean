/-
  ConwayLattice/R13Bridge.lean

  M8: Unconditional formalization of `R13` (`rank_{F₇}(M_sS)` odd, `≤ 13`, and
  `χ₇(det Q') = +1` on `N*/N` at `rank_{F₇}(M_sS) = 13`) directly on
  `Matrix99.Z2Quotient.QuotientSystem Q S`, via Milgram's formula for the index-2
  even sublattice `N₀` of the rank-22 odd eigenlattice `N = im_ℤ(Mp_sys S)`.

  Status: PROVED (classical), axioms `[propext, Classical.choice, Quot.sound]`.
  Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`.
-/

import ConwayLattice.DiscriminantGroupMilgram
import ConwayLattice.R13QuadSumF7
import ConwayLattice.Order2Frame
import Conway.Z2Mod7Frame
import Conway.Z2D1Reduction
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic

namespace ConwayLattice
namespace R13Bridge

open Complex Real Finset Matrix
open ConwayLattice.Order2Frame (Mp Mp_sys Mp_symm Mp_sys_sq frame_gram_sys gMat SMat
  gMat_mul_transpose gMat_transpose_mul SMat_symm SMat_mul_gMat_transpose SMat_sq
  char_norm_sys_mod8)
open Matrix99.Z2Quotient (QuotientSystem g G sumI)
open Matrix99.Z2CD08 (MsS)
open Matrix99.Z2QuotientSpectrum (S_diag_zero)
open Matrix99.Z2Mod7Frame (MsS_entry row_sum_even)

abbrev Ix := Fin 7 ⊕ Fin 42

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ## Section 1. `MsSMat`, `V4` Schur congruence, and `rankMod7` -/

section RankMod7

/-- The `42 × 42` integer matrix `M_sS = 12 I - G - 4 S`. -/
def MsSMat (S : Fin 42 → Fin 42 → ℤ) : Matrix (Fin 42) (Fin 42) ℤ :=
  Matrix.of (MsS S)

/-- `F₇`-rank of an integer square matrix, defined as the `ZMod 7`-dimension of its column space. -/
noncomputable def rankMod7 {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) : ℕ :=
  Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (M.map (Int.cast : ℤ → ZMod 7))))

/-- Explicit `49 × 49` block-lower-triangular matrix `V4 = [[4 I_7, 0], [gᵀ, 4 I_42]]`. -/
def V4Mat : Matrix Ix Ix ℤ :=
  Matrix.fromBlocks ((4 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)) 0 gMatᵀ
    ((4 : ℤ) • (1 : Matrix (Fin 42) (Fin 42) ℤ))

/-- Helper: `MsSMat S = 12 • 1 - gMatᵀ * gMat - 4 • SMat S`. -/
theorem MsSMat_eq (S : Fin 42 → Fin 42 → ℤ) :
    MsSMat S = (12 : ℤ) • (1 : Matrix (Fin 42) (Fin 42) ℤ) - gMatᵀ * gMat - (4 : ℤ) • SMat S := by
  ext o o'
  simp only [MsSMat, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    SMat, smul_eq_mul, gMat_transpose_mul o o', MsS_entry S o o']
  unfold Matrix99.Z2CD08.dl Matrix99.Z2CD08.Gm
  split_ifs <;> ring

/-- Exact integer Schur congruence `V4Mat * Mp_sys S * V4Matᵀ = diag(64 I_7, 4 M_sS)`. -/
theorem V4Mat_mul_Mp_mul_transpose (S : Fin 42 → Fin 42 → ℤ) :
    V4Mat * Mp_sys S * V4Matᵀ =
      Matrix.fromBlocks ((64 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)) 0 0 ((4 : ℤ) • MsSMat S) := by
  have h1 : V4Mat * Mp_sys S =
      Matrix.fromBlocks ((16 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)) ((-4 : ℤ) • gMat) 0 (MsSMat S) := by
    unfold V4Mat Mp_sys Mp
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.zero_mul, add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    · rw [Matrix.zero_mul, add_zero, Matrix.smul_mul, Matrix.one_mul, smul_neg, neg_smul]
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_neg, add_neg_cancel]
    · rw [MsSMat_eq S, Matrix.mul_neg, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul]
      norm_num
      abel
  rw [h1]
  unfold V4Mat
  rw [Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.transpose_transpose]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_zero, add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]
    norm_num
  · rw [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  · rw [Matrix.zero_mul, zero_add, Matrix.mul_smul, Matrix.mul_one]

/-- `rankMod7` is submultiplicative on the right. -/
lemma finrank_range_mul_le_left {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Matrix α β (ZMod 7)) (Q : Matrix β γ (ZMod 7)) :
    Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (P * Q))) ≤
      Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin P)) := by
  have hle : LinearMap.range (Matrix.mulVecLin (P * Q)) ≤ LinearMap.range (Matrix.mulVecLin P) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Q.mulVec v, by simp [Matrix.mulVec_mulVec]⟩
  exact Submodule.finrank_mono hle

/-- `rankMod7` is submultiplicative on the left. -/
lemma finrank_range_mul_le_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Matrix α β (ZMod 7)) (Q : Matrix β γ (ZMod 7)) :
    Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (P * Q))) ≤
      Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin Q)) := by
  have heq : LinearMap.range (Matrix.mulVecLin (P * Q)) =
      (LinearMap.range (Matrix.mulVecLin Q)).map (Matrix.mulVecLin P) := by
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_map, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨Q.mulVec v, ⟨v, rfl⟩, Matrix.mulVec_mulVec v P Q⟩
    · rintro ⟨y, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, (Matrix.mulVec_mulVec v P Q).symm⟩
  rw [heq]
  exact Submodule.finrank_map_le _ _

/-- `rankMod7 (Mp_sys S) = 7 + rankMod7 (MsSMat S)`. -/
theorem rankMod7_Mp_sys (S : Fin 42 → Fin 42 → ℤ) :
    rankMod7 (Mp_sys S) = 7 + rankMod7 (MsSMat S) := by
  let f : ℤ →+* ZMod 7 := Int.castRingHom (ZMod 7)
  let V7 : Matrix Ix Ix (ZMod 7) := V4Mat.map f
  let M7 : Matrix Ix Ix (ZMod 7) := (Mp_sys S).map f
  let g7 : Matrix (Fin 7) (Fin 42) (ZMod 7) := gMat.map f
  let Ms7 : Matrix (Fin 42) (Fin 42) (ZMod 7) := (MsSMat S).map f
  let D7 : Matrix Ix Ix (ZMod 7) :=
    Matrix.fromBlocks (1 : Matrix (Fin 7) (Fin 7) (ZMod 7)) 0 0 ((4 : ZMod 7) • Ms7)
  have hV7_eq : V7 = Matrix.fromBlocks ((4 : ZMod 7) • (1 : Matrix (Fin 7) (Fin 7) (ZMod 7))) 0
      g7ᵀ ((4 : ZMod 7) • (1 : Matrix (Fin 42) (Fin 42) (ZMod 7))) := by
    ext x y
    cases x <;> cases y <;>
      simp only [V7, V4Mat, g7, f, Matrix.map_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, Matrix.transpose_apply,
        smul_eq_mul, map_zero, map_mul, map_ofNat]
    · split_ifs <;> simp
    · split_ifs <;> simp
  let V7inv : Matrix Ix Ix (ZMod 7) :=
    Matrix.fromBlocks ((2 : ZMod 7) • (1 : Matrix (Fin 7) (Fin 7) (ZMod 7))) 0
      ((-4 : ZMod 7) • g7ᵀ) ((2 : ZMod 7) • (1 : Matrix (Fin 42) (Fin 42) (ZMod 7)))
  have h42 : (4 : ZMod 7) * 2 = 1 := by decide
  have h24 : (2 : ZMod 7) * 4 = 1 := by decide
  have hV7_mul_inv : V7 * V7inv = 1 := by
    rw [hV7_eq]
    dsimp only [V7inv]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.zero_mul, add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        h42, one_smul]
    · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← add_smul]
      have h0 : (2 : ZMod 7) + 4 * (-4 : ZMod 7) = 0 := by decide
      rw [h0, zero_smul]
    · rw [Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        h42, one_smul]
  have hV7inv_mul : V7inv * V7 = 1 := by
    rw [hV7_eq]
    dsimp only [V7inv]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.zero_mul, add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        h24, one_smul]
    · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← add_smul]
      have h0 : (4 : ZMod 7) * (-4 : ZMod 7) + 2 = 0 := by decide
      rw [h0, zero_smul]
    · rw [Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        h24, one_smul]
  have hcong : V7 * M7 * V7ᵀ = D7 := by
    have hmap : (V4Mat * Mp_sys S * V4Matᵀ).map f = V7 * M7 * V7ᵀ := by
      simp only [V7, M7, Matrix.map_mul, Matrix.transpose_map]
    rw [← hmap, V4Mat_mul_Mp_mul_transpose S]
    ext x y
    cases x <;> cases y <;>
      simp only [D7, Ms7, f, Matrix.map_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul,
        map_zero, map_mul, map_ofNat]
    · split_ifs
      · decide
      · simp
  have hM7_eq : M7 = V7inv * D7 * V7invᵀ := by
    calc
      M7 = 1 * M7 * 1 := by simp
      _ = (V7inv * V7) * M7 * (V7ᵀ * V7invᵀ) := by
            rw [hV7inv_mul, ← Matrix.transpose_mul, hV7inv_mul, Matrix.transpose_one]
      _ = V7inv * (V7 * M7 * V7ᵀ) * V7invᵀ := by simp only [Matrix.mul_assoc]
      _ = V7inv * D7 * V7invᵀ := by rw [hcong]
  have hrank_eq : Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin M7)) =
      Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin D7)) := by
    apply le_antisymm
    · rw [hM7_eq]
      exact (finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)
    · rw [← hcong]
      exact (finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)
  change Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin M7)) =
    7 + Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin Ms7))
  rw [hrank_eq]
  let eSum : (Ix → ZMod 7) ≃ₗ[ZMod 7] (Fin 7 → ZMod 7) × (Fin 42 → ZMod 7) :=
    LinearEquiv.sumArrowLequivProdArrow (Fin 7) (Fin 42) (ZMod 7) (ZMod 7)
  have hD7_apply : ∀ v : Ix → ZMod 7,
      eSum (D7.mulVec v) = (fun i => v (Sum.inl i), ((4 : ZMod 7) • Ms7).mulVec (fun o => v (Sum.inr o))) := by
    intro v
    ext i
    · change (D7.mulVec v) (Sum.inl i) = v (Sum.inl i)
      simp [D7, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    · change (D7.mulVec v) (Sum.inr i) = ((4 : ZMod 7) • Ms7).mulVec (fun o => v (Sum.inr o)) i
      simp [D7, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h4Ms_range : LinearMap.range (Matrix.mulVecLin ((4 : ZMod 7) • Ms7)) =
      LinearMap.range (Matrix.mulVecLin Ms7) := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨(4 : ZMod 7) • v, by rw [Matrix.mulVec_smul]⟩
    · rintro ⟨v, rfl⟩
      refine ⟨(2 : ZMod 7) • v, ?_⟩
      rw [Matrix.mulVec_smul, smul_smul, h42, one_smul]
  let φ : LinearMap.range (Matrix.mulVecLin D7) ≃ₗ[ZMod 7]
      (Fin 7 → ZMod 7) × LinearMap.range (Matrix.mulVecLin Ms7) :=
    { toFun := fun x =>
        ⟨(eSum x.1).1, ⟨(eSum x.1).2, by
          rcases x.2 with ⟨v, hv⟩
          rw [← hv, Matrix.mulVecLin_apply, hD7_apply v, ← h4Ms_range]
          exact ⟨fun o => v (Sum.inr o), rfl⟩⟩⟩
      invFun := fun p =>
        ⟨eSum.symm (p.1, p.2.1), by
          rcases p.2.2 with ⟨w, hw⟩
          refine ⟨Sum.elim p.1 ((2 : ZMod 7) • w), ?_⟩
          apply eSum.injective
          rw [LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, hD7_apply]
          ext i
          · rfl
          · simp only [Sum.elim_inr, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, h24,
              one_smul]
            have hw' : Ms7.mulVec w = p.2.1 := hw
            rw [hw']⟩
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp
      left_inv := fun x => by
        apply Subtype.ext
        exact eSum.symm_apply_apply x.1
      right_inv := fun p => by
        ext i
        · simp [eSum]
        · simp [eSum] }
  rw [φ.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]

/-- Row sums of the fixed `7 × 42` incidence matrix `g` are all even. -/
theorem g_row_sum_even (i : Fin 7) : (∑ o : Fin 42, g i o) % 2 = 0 := by
  have hall : (List.finRange 7).all (fun j =>
      ((List.finRange 42).map (fun o => g j o)).sum % 2 == 0) = true := by
    decide +kernel
  have hi := List.all_eq_true.mp hall i (List.mem_finRange i)
  have hEq : ((List.finRange 42).map (fun o => g i o)).sum % 2 = 0 := of_decide_eq_true hi
  simpa [Fin.sum_univ_def] using hEq

end RankMod7

/-! ## Section 2. Rank-22 Gram Matrix `A_N` and 7-Dual `B_N` for `Mp_sys S` -/

section Rank22Lattice

/-- Complete rank-22 eigenlattice package derived from any `QuotientSystem Q S`. -/
structure Rank22System (S : Fin 42 → Fin 42 → ℤ) where
  E : Matrix Ix (Fin 22) ℤ
  R : Matrix (Fin 22) Ix ℤ
  A : Matrix (Fin 22) (Fin 22) ℤ
  B : Matrix (Fin 22) (Fin 22) ℤ
  k : ℕ
  w : Fin 22 → ℤ
  hRE : R * E = 1
  hMER : Mp_sys S * E * R = Mp_sys S
  hRME : R * (Mp_sys S * E) = (7 : ℤ) • 1
  hA_eq : A = Eᵀ * Mp_sys S * E
  hB_eq : B = R * Rᵀ
  hM_eq : Mp_sys S = Rᵀ * A * R
  hA_symm : A.IsSymm
  hB_symm : B.IsSymm
  hAB : A * B = (7 : ℤ) • 1
  hBA : B * A = (7 : ℤ) • 1
  hA_pos : ∀ v : Fin 22 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A.mulVec v
  hA_odd : ∃ i₀ : Fin 22, ¬ Even (A i₀ i₀)
  hk_le : k ≤ 22
  hA_det : A.det = 7 ^ k
  hB_det : B.det = 7 ^ (22 - k)
  hr_le : rankMod7 (MsSMat S) ≤ 15
  hk_eq : k = 15 - rankMod7 (MsSMat S)
  hw_char : ∀ x : Fin 22 → ℤ,
    ((x ⬝ᵥ A.mulVec x : ℤ) : ZMod 2) = ((w ⬝ᵥ A.mulVec x : ℤ) : ZMod 2)
  hw_norm_mod8 : (w ⬝ᵥ A.mulVec w) % 8 = 2

/-- Trace of `Mp_sys S` is `154 = 7 * 22` for every `QuotientSystem Q S`. -/
theorem trace_Mp_sys {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : Matrix.trace (Mp_sys S) = 154 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  have hL : ∑ i : Fin 7, Mp_sys S (Sum.inl i) (Sum.inl i) = 28 := by
    have h4 : ∀ i : Fin 7, Mp_sys S (Sum.inl i) (Sum.inl i) = 4 := fun i => by
      simp only [Mp_sys, Mp, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
    simp [h4]
  have hR : ∑ o : Fin 42, Mp_sys S (Sum.inr o) (Sum.inr o) = 126 := by
    have h3 : ∀ o : Fin 42, Mp_sys S (Sum.inr o) (Sum.inr o) = 3 := fun o => by
      simp only [Mp_sys, Mp, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, SMat, Matrix.of_apply, S_diag_zero h o,
        sub_zero]
    simp [h3]
  rw [hL, hR]
  norm_num

/-- For a square matrix `A` with `A * B = 7 • 1`, `discGroup A` is canonically isomorphic
(as an additive group) to the `F₇`-cokernel `(Fin n → ZMod 7) ⧸ range (A mod 7)`. -/
noncomputable def discGroupEquivCokerMod7 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (hAB : A * B = (7 : ℤ) • 1) :
    Matrix.DiscriminantGroup A ≃ₗ[ℤ]
      (Fin n → ZMod 7) ⧸ LinearMap.range (Matrix.mulVecLin (A.map (Int.cast : ℤ → ZMod 7))) := by
  let A7 : Matrix (Fin n) (Fin n) (ZMod 7) := A.map (Int.cast : ℤ → ZMod 7)
  let K7 : Submodule (ZMod 7) (Fin n → ZMod 7) := LinearMap.range (Matrix.mulVecLin A7)
  let red : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ZMod 7) :=
    { toFun := fun x i => (x i : ZMod 7)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  let φ_lin : (Fin n → ℤ) →ₗ[ℤ] ((Fin n → ZMod 7) ⧸ K7) :=
    (K7.mkQ.restrictScalars ℤ).comp red
  have hker : LinearMap.ker φ_lin = Matrix.discSubmodule A := by
    ext x
    simp only [LinearMap.mem_ker, φ_lin, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, K7, LinearMap.mem_range,
      Matrix.mulVecLin_apply, Matrix.discSubmodule]
    constructor
    · rintro ⟨u7, hu7⟩
      let u : Fin n → ℤ := fun i => (u7 i).val
      have hu_mod : red u = u7 := by
        ext i; simp [red, u]
      have hdiff_zero : red (x - A.mulVec u) = 0 := by
        ext i
        have hi : (A7.mulVec u7) i = (x i : ZMod 7) := congrFun hu7 i
        have hAu : ((A.mulVec u) i : ZMod 7) = (A7.mulVec u7) i := by
          simp only [Matrix.mulVec, dotProduct, A7, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show (u j : ZMod 7) = u7 j from congrFun hu_mod j]
        change ((x i - (A.mulVec u) i : ℤ) : ZMod 7) = 0
        rw [Int.cast_sub, hAu, hi, sub_self]
      have hdvd : ∀ i : Fin n, (7 : ℤ) ∣ (x - A.mulVec u) i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp (congrFun hdiff_zero i)
      choose y hy using hdvd
      have hy_vec : x - A.mulVec u = (7 : ℤ) • y := by ext i; exact hy i
      refine ⟨u + B.mulVec y, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hAB, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← hy_vec]
      abel
    · rintro ⟨u, rfl⟩
      refine ⟨red u, ?_⟩
      ext i
      simp only [red, LinearMap.coe_mk, AddHom.coe_mk, A7, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  have hsurj : Function.Surjective φ_lin := by
    intro q
    induction q using Submodule.Quotient.induction_on with | _ v =>
    refine ⟨fun i => (v i).val, ?_⟩
    change Submodule.Quotient.mk (p := K7) (red (fun i => (v i).val)) = Submodule.Quotient.mk v
    congr 1
    ext i
    simp [red]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ_lin.quotKerEquivOfSurjective hsurj)

/-- Helper: from `E, R` factoring `M' = Mp_sys S`, build the full `Rank22System S` without
unfolding `E, R, M'` during determinant / rank reasoning. -/
private theorem rank22System_of_factors {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (E : Matrix Ix (Fin 22) ℤ) (R : Matrix (Fin 22) Ix ℤ)
    (hRE : R * E = 1) (hMER : Mp_sys S * E * R = Mp_sys S)
    (hRME : R * (Mp_sys S * E) = (7 : ℤ) • 1) : Nonempty (Rank22System S) := by
  let M' : Matrix Ix Ix ℤ := Mp_sys S
  have hM'_symm : M'ᵀ = M' := Mp_symm gMat (SMat S) (SMat_symm h)
  have hM'_gram : M'ᵀ * M' = (7 : ℤ) • M' := frame_gram_sys h
  generalize hX_def : M' * E = X
  generalize hA_def : Eᵀ * M' * E = A
  generalize hB_def : R * Rᵀ = B
  have hMER' : X * R = M' := by rw [← hX_def]; exact hMER
  have hRME' : R * X = (7 : ℤ) • 1 := by rw [← hX_def]; exact hRME
  have hA_symm : A.IsSymm := by
    rw [Matrix.IsSymm, ← hA_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM'_symm, Matrix.mul_assoc]
  have hB_symm : B.IsSymm := by
    rw [Matrix.IsSymm, ← hB_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hX_gram : Xᵀ * X = (7 : ℤ) • A := by
    calc
      Xᵀ * X = Eᵀ * (M'ᵀ * M') * E := by
        rw [← hX_def, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc M'ᵀ]
      _ = Eᵀ * ((7 : ℤ) • M') * E := by rw [hM'_gram]
      _ = (7 : ℤ) • A := by rw [← hA_def, Matrix.mul_smul, Matrix.smul_mul]
  have hAR : A * R = Xᵀ := by
    have h7 : (7 : ℤ) • (A * R) = (7 : ℤ) • Xᵀ := by
      calc
        (7 : ℤ) • (A * R) = ((7 : ℤ) • A) * R := by rw [Matrix.smul_mul]
        _ = (Xᵀ * X) * R := by rw [hX_gram]
        _ = Xᵀ * (X * R) := by rw [Matrix.mul_assoc]
        _ = Xᵀ * M' := by rw [hMER']
        _ = Eᵀ * (M'ᵀ * M') := by rw [← hX_def, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Eᵀ * ((7 : ℤ) • M') := by rw [hM'_gram]
        _ = (7 : ℤ) • (Eᵀ * M'ᵀ) := by rw [Matrix.mul_smul, hM'_symm]
        _ = (7 : ℤ) • Xᵀ := by rw [← hX_def, Matrix.transpose_mul]
    ext i j
    have hij := congrFun (congrFun h7 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ (by decide : (7 : ℤ) ≠ 0) hij
  have hM_eq : M' = Rᵀ * A * R := by
    calc
      M' = M'ᵀ := hM'_symm.symm
      _ = (X * R)ᵀ := by rw [hMER']
      _ = Rᵀ * Xᵀ := by rw [Matrix.transpose_mul]
      _ = Rᵀ * (A * R) := by rw [hAR]
      _ = Rᵀ * A * R := (Matrix.mul_assoc Rᵀ A R).symm
  have hAB : A * B = (7 : ℤ) • 1 := by
    calc
      A * B = (A * R) * Rᵀ := by rw [← hB_def, ← Matrix.mul_assoc]
      _ = Xᵀ * Rᵀ := by rw [hAR]
      _ = (R * X)ᵀ := (Matrix.transpose_mul R X).symm
      _ = ((7 : ℤ) • (1 : Matrix (Fin 22) (Fin 22) ℤ))ᵀ := by rw [hRME']
      _ = (7 : ℤ) • 1 := by rw [Matrix.transpose_smul, Matrix.transpose_one]
  have hBA : B * A = (7 : ℤ) • 1 := by
    calc
      B * A = Bᵀ * Aᵀ := by rw [hB_symm.eq, hA_symm.eq]
      _ = (A * B)ᵀ := (Matrix.transpose_mul A B).symm
      _ = ((7 : ℤ) • (1 : Matrix (Fin 22) (Fin 22) ℤ))ᵀ := by rw [hAB]
      _ = (7 : ℤ) • 1 := by rw [Matrix.transpose_smul, Matrix.transpose_one]
  have hA_pos : ∀ v : Fin 22 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A.mulVec v := by
    intro v hv
    have h7val : 7 * (v ⬝ᵥ A.mulVec v) = (X.mulVec v) ⬝ᵥ (X.mulVec v) := by
      calc
        7 * (v ⬝ᵥ A.mulVec v) = v ⬝ᵥ ((7 : ℤ) • A).mulVec v := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        _ = v ⬝ᵥ (Xᵀ * X).mulVec v := by rw [hX_gram]
        _ = (X.mulVec v) ⬝ᵥ (X.mulVec v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hXv_ne : X.mulVec v ≠ 0 := by
      intro h0
      apply hv
      have h1 : R.mulVec (X.mulVec v) = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, hRME', Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      ext i
      have hi := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (by decide : (7 : ℤ) ≠ 0)
    have hsum_pos : 0 < (X.mulVec v) ⬝ᵥ (X.mulVec v) := by
      have hne_i : ∃ a : Ix, X.mulVec v a ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hXv_ne (funext hall)
      obtain ⟨a₀, ha₀⟩ := hne_i
      exact Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨a₀, Finset.mem_univ a₀, mul_self_pos.mpr ha₀⟩
    omega
  have hA_odd : ∃ i₀ : Fin 22, ¬ Even (A i₀ i₀) := by
    by_contra hall
    push Not at hall
    let u : Ix → ℤ := Pi.single (Sum.inr 0) 1
    have h1 : (R.mulVec u) ⬝ᵥ A.mulVec (R.mulVec u) = u ⬝ᵥ M'.mulVec u := by
      calc
        (R.mulVec u) ⬝ᵥ A.mulVec (R.mulVec u)
            = (u ᵥ* Rᵀ) ⬝ᵥ (A * R).mulVec u := by
              rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
        _ = u ⬝ᵥ (Rᵀ * (A * R)).mulVec u := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = u ⬝ᵥ M'.mulVec u := by rw [← Matrix.mul_assoc, ← hM_eq]
    have h2 : u ⬝ᵥ M'.mulVec u = 3 := by
      have hu : u ⬝ᵥ M'.mulVec u = M' (Sum.inr 0) (Sum.inr 0) := by
        simp [u, Matrix.mulVec_single]
      rw [hu]
      simp only [M', Mp_sys, Mp, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, SMat, Matrix.of_apply, S_diag_zero h 0,
        sub_zero]
    have hev := Matrix.quad_even_of_symm_diag_even A hA_symm hall (R.mulVec u)
    rw [h1, h2] at hev
    obtain ⟨t, ht⟩ := hev
    omega
  have hAdet_pos : 0 < A.det := Matrix.det_pos_of_symm_pos A hA_symm hA_pos
  have hdet_prod : A.det * B.det = 7 ^ 22 := by
    have h1 := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h1
    exact h1
  have hAdet_dvd : A.det.natAbs ∣ 7 ^ 22 := by
    refine ⟨B.det.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hdet_prod
    rw [Int.natAbs_mul, Int.natAbs_pow, show (7 : ℤ).natAbs = 7 from rfl] at h1
    exact h1.symm
  obtain ⟨k, hk_le, hk_abs⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hAdet_dvd
  have hA_det : A.det = 7 ^ k := by
    have h1 : (A.det.natAbs : ℤ) = A.det := Int.natAbs_of_nonneg hAdet_pos.le
    rw [← h1, hk_abs, Nat.cast_pow]
    rfl
  have hB_det : B.det = 7 ^ (22 - k) := by
    have hpow : (7 : ℤ) ^ k * 7 ^ (22 - k) = 7 ^ 22 := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    have h7k_ne : (7 : ℤ) ^ k ≠ 0 := by positivity
    apply mul_left_cancel₀ h7k_ne
    rw [← hA_det, hdet_prod, ← hpow, hA_det]
  have hrank_AM : rankMod7 A = rankMod7 M' := by
    apply le_antisymm
    · have hA7 : A.map (Int.cast : ℤ → ZMod 7) =
          (E.map (Int.cast : ℤ → ZMod 7))ᵀ * (M'.map (Int.cast : ℤ → ZMod 7)) *
            (E.map (Int.cast : ℤ → ZMod 7)) := by
        rw [← hA_def]
        change (Eᵀ * M' * E).map (Int.castRingHom (ZMod 7)) = _
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
        rfl
      unfold rankMod7
      rw [hA7]
      exact (finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)
    · have hM7 : M'.map (Int.cast : ℤ → ZMod 7) =
          (R.map (Int.cast : ℤ → ZMod 7))ᵀ * (A.map (Int.cast : ℤ → ZMod 7)) *
            (R.map (Int.cast : ℤ → ZMod 7)) := by
        rw [hM_eq]
        change (Rᵀ * A * R).map (Int.castRingHom (ZMod 7)) = _
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
        rfl
      unfold rankMod7
      rw [hM7]
      exact (finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)
  have hrank_M : rankMod7 M' = 7 + rankMod7 (MsSMat S) := rankMod7_Mp_sys S
  have hrank_A_le : rankMod7 A ≤ 22 := by
    have h1 := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin (A.map (Int.cast : ℤ → ZMod 7))))
    rw [Module.finrank_fin_fun] at h1
    exact h1
  have hr_le : rankMod7 (MsSMat S) ≤ 15 := by omega
  have hk_eq_22 : k = 22 - rankMod7 A := by
    let eQ := discGroupEquivCokerMod7 A B hAB
    have hcard1 : Nat.card (Matrix.DiscriminantGroup A) = 7 ^ k := by
      rw [Matrix.natCard_discriminantGroup A hAdet_pos.ne', hk_abs]
    have hcard2 : Nat.card ((Fin 22 → ZMod 7) ⧸
        LinearMap.range (Matrix.mulVecLin (A.map (Int.cast : ℤ → ZMod 7)))) =
        7 ^ (22 - rankMod7 A) := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card]
      congr 1
      have hsum := Submodule.finrank_quotient_add_finrank
        (LinearMap.range (Matrix.mulVecLin (A.map (Int.cast : ℤ → ZMod 7))))
      rw [Module.finrank_fin_fun] at hsum
      change Module.finrank (ZMod 7) _ = 22 - rankMod7 A
      unfold rankMod7
      omega
    have hcard_eq : Nat.card (Matrix.DiscriminantGroup A) =
        Nat.card ((Fin 22 → ZMod 7) ⧸
          LinearMap.range (Matrix.mulVecLin (A.map (Int.cast : ℤ → ZMod 7)))) :=
      Nat.card_congr eQ.toEquiv
    rw [hcard1, hcard2] at hcard_eq
    exact Nat.pow_right_injective (by decide : 1 < 7) hcard_eq
  have hk_eq : k = 15 - rankMod7 (MsSMat S) := by omega
  let v₀ : Ix → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)
  let w : Fin 22 → ℤ := R.mulVec v₀
  have hdiag_v₀ : ∀ a : Ix, ((∑ b : Ix, M' a b * v₀ b : ℤ) : ZMod 2) = (M' a a : ZMod 2) := by
    intro a
    cases a with
    | inl i =>
      have hsum : ∑ b : Ix, M' (Sum.inl i) b * v₀ b = -∑ o : Fin 42, g i o := by
        rw [Fintype.sum_sum_type]
        simp [v₀, M', Mp_sys, Mp, gMat, Finset.sum_neg_distrib]
      have hdiag : M' (Sum.inl i) (Sum.inl i) = 4 := by
        simp only [M', Mp_sys, Mp, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [hsum, hdiag]
      have h2g : (2 : ℤ) ∣ -∑ o : Fin 42, g i o :=
        dvd_neg.mpr (Int.dvd_of_emod_eq_zero (g_row_sum_even i))
      have h0L : ((-∑ o : Fin 42, g i o : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2g
      have h0R : ((4 : ℤ) : ZMod 2) = 0 := by decide
      rw [h0L, h0R]
    | inr o =>
      have hsum : ∑ b : Ix, M' (Sum.inr o) b * v₀ b = 3 - ∑ o' : Fin 42, S o o' := by
        rw [Fintype.sum_sum_type]
        simp only [v₀, Sum.elim_inl, Sum.elim_inr, mul_zero, mul_one, Finset.sum_const_zero,
          zero_add, M', Mp_sys, Mp, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, SMat, Matrix.of_apply, Finset.sum_sub_distrib]
        simp
      have hdiag : M' (Sum.inr o) (Sum.inr o) = 3 := by
        simp only [M', Mp_sys, Mp, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, SMat, Matrix.of_apply, S_diag_zero h o,
          sub_zero]
      rw [hsum, hdiag]
      have hrow : (2 : ℤ) ∣ ∑ o' : Fin 42, S o o' := by
        have hr := row_sum_even h o
        simpa [sumI, Fin.sum_univ_def] using hr
      have h0 : ((∑ o' : Fin 42, S o o' : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hrow
      rw [Int.cast_sub, h0, sub_zero]
  have hw_char : ∀ x : Fin 22 → ℤ,
      ((x ⬝ᵥ A.mulVec x : ℤ) : ZMod 2) = ((w ⬝ᵥ A.mulVec x : ℤ) : ZMod 2) := by
    intro x
    let z : Ix → ℤ := E.mulVec x
    have hL : x ⬝ᵥ A.mulVec x = ∑ a : Ix, ∑ b : Ix, z a * M' a b * z b := by
      have h1 : x ⬝ᵥ A.mulVec x = z ⬝ᵥ M'.mulVec z := by
        calc
          x ⬝ᵥ A.mulVec x = x ⬝ᵥ (Eᵀ * (M' * E)).mulVec x := by rw [← hA_def, Matrix.mul_assoc]
          _ = (x ᵥ* Eᵀ) ⬝ᵥ M'.mulVec z := by
                rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
          _ = z ⬝ᵥ M'.mulVec z := by rw [Matrix.vecMul_transpose]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    have hR : w ⬝ᵥ A.mulVec x = ∑ a : Ix, ∑ b : Ix, v₀ a * M' a b * z b := by
      have hRx : R.mulVec z = x := by
        simp only [z, Matrix.mulVec_mulVec, hRE, Matrix.one_mulVec]
      have h1 : w ⬝ᵥ A.mulVec x = v₀ ⬝ᵥ M'.mulVec z := by
        calc
          w ⬝ᵥ A.mulVec x = (v₀ ᵥ* Rᵀ) ⬝ᵥ (A * R).mulVec z := by
            rw [Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, hRx]
          _ = v₀ ⬝ᵥ (Rᵀ * (A * R)).mulVec z := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = v₀ ⬝ᵥ M'.mulVec z := by rw [← Matrix.mul_assoc, ← hM_eq]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hL, hR]
    exact ConwayLattice.R13Oddity.char_vector_of_diag M' (fun a b => by
      have := congrFun (congrFun hM'_symm b) a
      simpa [Matrix.transpose_apply] using this) v₀ hdiag_v₀ z
  have hw_norm_mod8 : (w ⬝ᵥ A.mulVec w) % 8 = 2 := by
    have h1 : w ⬝ᵥ A.mulVec w = v₀ ⬝ᵥ M'.mulVec v₀ := by
      calc
        w ⬝ᵥ A.mulVec w = (v₀ ᵥ* Rᵀ) ⬝ᵥ (A * R).mulVec v₀ := by
          rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
        _ = v₀ ⬝ᵥ (Rᵀ * (A * R)).mulVec v₀ := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = v₀ ⬝ᵥ M'.mulVec v₀ := by rw [← Matrix.mul_assoc, ← hM_eq]
    have h2 : v₀ ⬝ᵥ M'.mulVec v₀ = 126 - ∑ o : Fin 42, ∑ o' : Fin 42, S o o' := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, v₀, Sum.elim_inl, Sum.elim_inr,
        zero_mul, one_mul, mul_zero, mul_one, Finset.sum_const_zero, zero_add]
      have hinner : ∀ o : Fin 42,
          ∑ o' : Fin 42, M' (Sum.inr o) (Sum.inr o') = 3 - ∑ o' : Fin 42, S o o' := by
        intro o
        simp only [M', Mp_sys, Mp, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, SMat, Matrix.of_apply, Finset.sum_sub_distrib]
        simp
      simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [h1, h2]
    exact char_norm_sys_mod8 h
  exact ⟨{
    E := E, R := R, A := A, B := B, k := k, w := w,
    hRE := hRE, hMER := hMER, hRME := hRME,
    hA_eq := hA_def.symm, hB_eq := hB_def.symm, hM_eq := hM_eq,
    hA_symm := hA_symm, hB_symm := hB_symm,
    hAB := hAB, hBA := hBA,
    hA_pos := hA_pos, hA_odd := hA_odd,
    hk_le := hk_le, hA_det := hA_det, hB_det := hB_det,
    hr_le := hr_le, hk_eq := hk_eq,
    hw_char := hw_char, hw_norm_mod8 := hw_norm_mod8 }⟩

/-- Existence of the complete `Rank22System S` for any `QuotientSystem Q S`. -/
theorem exists_rank22System {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : Nonempty (Rank22System S) := by
  let M' : Matrix Ix Ix ℤ := Mp_sys S
  have hM'_sq : M' * M' = (7 : ℤ) • M' := Mp_sys_sq h
  let fM : (Ix → ℤ) →ₗ[ℤ] (Ix → ℤ) := Matrix.toLin' M'
  let U : Submodule ℤ (Ix → ℤ) := LinearMap.range fM
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ Ix) U
  have hb_mem : ∀ i : Fin n, ∃ e : Ix → ℤ, M'.mulVec e = (b i : Ix → ℤ) := fun i => (b i).2
  choose eVec heVec using hb_mem
  let E0 : Matrix Ix (Fin n) ℤ := Matrix.of fun a i => eVec i a
  let X0 : Matrix Ix (Fin n) ℤ := M' * E0
  have hX0_col : ∀ i : Fin n, X0.mulVec (Pi.single i 1) = (b i : Ix → ℤ) := by
    intro i
    change (M' * E0).mulVec (Pi.single i 1) = (b i : Ix → ℤ)
    rw [← Matrix.mulVec_mulVec]
    have hE0_col : E0.mulVec (Pi.single i 1) = eVec i := by
      ext a; simp [E0, Matrix.mulVec_single]
    rw [hE0_col, heVec i]
  have hX0_mulVec : ∀ c : Fin n → ℤ, X0.mulVec c = (b.equivFun.symm c : Ix → ℤ) := by
    intro c
    have h1 : c = ∑ i : Fin n, c i • Pi.single i (1 : ℤ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [h1]
    rw [Matrix.mulVec_sum]
    have h2 : (b.equivFun.symm c : Ix → ℤ) = ∑ i : Fin n, c i • (b i : Ix → ℤ) := by
      have hb_eq : b.equivFun.symm c = ∑ i : Fin n, c i • b i := by
        simp [Module.Basis.equivFun_symm_apply]
      rw [hb_eq, Submodule.coe_sum]
      simp
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hX0_col i]
  let R0_lin : (Ix → ℤ) →ₗ[ℤ] (Fin n → ℤ) := b.equivFun.toLinearMap.comp (fM.rangeRestrict)
  let R0 : Matrix (Fin n) Ix ℤ := LinearMap.toMatrix' R0_lin
  have hR0_mulVec : ∀ v : Ix → ℤ, R0.mulVec v = b.equivFun ⟨M'.mulVec v, ⟨v, rfl⟩⟩ := by
    intro v
    change (LinearMap.toMatrix' R0_lin).mulVec v = _
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  have hR0E0 : R0 * E0 = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hE0_col : E0.mulVec (Pi.single i 1) = eVec i := by
      ext a; simp [E0, Matrix.mulVec_single]
    rw [hE0_col, hR0_mulVec]
    have hsub : (⟨M'.mulVec (eVec i), ⟨eVec i, rfl⟩⟩ : U) = b i := Subtype.ext (heVec i)
    rw [hsub]
    ext j
    simp [Pi.single_apply, eq_comm]
  have hX0R0 : X0 * R0 = M' := by
    apply Matrix.ext_of_mulVec_single
    intro a
    rw [← Matrix.mulVec_mulVec, hR0_mulVec, hX0_mulVec]
    simp
  have hR0X0 : R0 * X0 = (7 : ℤ) • 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hR0_mulVec]
    have hMx : M'.mulVec (X0.mulVec (Pi.single i 1)) = (7 : ℤ) • (b i : Ix → ℤ) := by
      rw [hX0_col i, ← heVec i, Matrix.mulVec_mulVec, hM'_sq, Matrix.smul_mulVec, heVec i]
    have hsub : (⟨M'.mulVec (X0.mulVec (Pi.single i 1)), ⟨X0.mulVec (Pi.single i 1), rfl⟩⟩ : U) =
        (7 : ℤ) • b i := Subtype.ext hMx
    rw [hsub, map_smul]
    ext j
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  have hn22 : n = 22 := by
    have htr1 : Matrix.trace M' = 154 := trace_Mp_sys h
    have htr2 : Matrix.trace (X0 * R0) = Matrix.trace (R0 * X0) := Matrix.trace_mul_comm X0 R0
    rw [hX0R0, hR0X0, htr1, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr2
    omega
  let e22 : Fin 22 ≃ Fin n := finCongr hn22.symm
  let E : Matrix Ix (Fin 22) ℤ := E0.submatrix id e22
  let R : Matrix (Fin 22) Ix ℤ := R0.submatrix e22 id
  have hRE : R * E = 1 := by
    ext i j
    have hmul : (R * E) i j = (R0 * E0) (e22 i) (e22 j) := by simp [R, E, Matrix.mul_apply]
    rw [hmul, hR0E0, Matrix.one_apply, Matrix.one_apply]; simp
  have hMER : Mp_sys S * E * R = Mp_sys S := by
    ext a b'
    have hME : M' * E = X0.submatrix id e22 := by ext x i; simp [X0, E, Matrix.mul_apply]
    change (M' * E * R) a b' = M' a b'
    rw [hME]
    have h1 : (X0.submatrix id e22 * R) a b' = (X0 * R0) a b' := by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, R]
      exact Equiv.sum_comp e22 (fun k => X0 a k * R0 k b')
    rw [h1, hX0R0]
  have hRME : R * (Mp_sys S * E) = (7 : ℤ) • 1 := by
    ext i j
    have hME : M' * E = X0.submatrix id e22 := by ext x k; simp [X0, E, Matrix.mul_apply]
    change (R * (M' * E)) i j = ((7 : ℤ) • (1 : Matrix (Fin 22) (Fin 22) ℤ)) i j
    rw [hME]
    have hmul : (R * X0.submatrix id e22) i j = (R0 * X0) (e22 i) (e22 j) := by
      simp [R, Matrix.mul_apply]
    rw [hmul, hR0X0, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    simp
  exact rank22System_of_factors h E R hRE hMER hRME

/-- Canonical choice of `Rank22System S` from `QuotientSystem Q S`. -/
noncomputable def mkRank22System {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : Rank22System S :=
  Classical.choice (exists_rank22System h)

end Rank22Lattice

/-! ## Section 3. Nondegenerate `F₇`-Discriminant Form `Q'` on `N*/N ≃ (ZMod 7)^k` -/

section DiscriminantFormF7

variable {S : Fin 42 → Fin 42 → ℤ}

/-- The mod-7 reduction `A₇` of `sys.A`. -/
def A7 (sys : Rank22System S) : Matrix (Fin 22) (Fin 22) (ZMod 7) :=
  sys.A.map (Int.cast : ℤ → ZMod 7)

/-- The mod-7 reduction `B₇` of `sys.B`. -/
def B7 (sys : Rank22System S) : Matrix (Fin 22) (Fin 22) (ZMod 7) :=
  sys.B.map (Int.cast : ℤ → ZMod 7)

/-- The `F₇`-vector space `V = (ZMod 7)²² / im(A₇) ≃ discGroup sys.A`. -/
abbrev DiscSpace (sys : Rank22System S) : Type :=
  (Fin 22 → ZMod 7) ⧸ LinearMap.range (Matrix.mulVecLin (A7 sys))

lemma A7_isSymm (sys : Rank22System S) : (A7 sys).IsSymm := by
  rw [Matrix.IsSymm, A7, ← Matrix.transpose_map, sys.hA_symm.eq]

lemma B7_isSymm (sys : Rank22System S) : (B7 sys).IsSymm := by
  rw [Matrix.IsSymm, B7, ← Matrix.transpose_map, sys.hB_symm.eq]

lemma B7_mul_A7 (sys : Rank22System S) : B7 sys * A7 sys = 0 := by
  have h1 : (sys.B * sys.A).map (Int.cast : ℤ → ZMod 7) = B7 sys * A7 sys := by
    change (sys.B * sys.A).map (Int.castRingHom (ZMod 7)) = _
    rw [Matrix.map_mul]; rfl
  rw [← h1, sys.hBA]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
  split_ifs <;> decide

lemma A7_mul_B7 (sys : Rank22System S) : A7 sys * B7 sys = 0 := by
  have h1 : (sys.A * sys.B).map (Int.cast : ℤ → ZMod 7) = A7 sys * B7 sys := by
    change (sys.A * sys.B).map (Int.castRingHom (ZMod 7)) = _
    rw [Matrix.map_mul]; rfl
  rw [← h1, sys.hAB]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
  split_ifs <;> decide

lemma finrank_discSpace (sys : Rank22System S) :
    Module.finrank (ZMod 7) (DiscSpace sys) = sys.k := by
  let eQ := discGroupEquivCokerMod7 sys.A sys.B sys.hAB
  have hAdet_ne : sys.A.det ≠ 0 := by rw [sys.hA_det]; positivity
  have hcard1 : Nat.card (Matrix.DiscriminantGroup sys.A) = 7 ^ sys.k := by
    rw [Matrix.natCard_discriminantGroup sys.A hAdet_ne, sys.hA_det]
    simp
  have hcard2 : Nat.card (DiscSpace sys) = 7 ^ Module.finrank (ZMod 7) (DiscSpace sys) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card]
  have heq : Nat.card (Matrix.DiscriminantGroup sys.A) = Nat.card (DiscSpace sys) :=
    Nat.card_congr eQ.toEquiv
  rw [hcard1, hcard2] at heq
  exact (Nat.pow_right_injective (by decide : 1 < 7) heq).symm

lemma rankMod7_B_eq_k (sys : Rank22System S) : rankMod7 sys.B = sys.k := by
  let eQ := discGroupEquivCokerMod7 sys.B sys.A sys.hBA
  have hBdet_ne : sys.B.det ≠ 0 := by rw [sys.hB_det]; positivity
  have hcard1 : Nat.card (Matrix.DiscriminantGroup sys.B) = 7 ^ (22 - sys.k) := by
    rw [Matrix.natCard_discriminantGroup sys.B hBdet_ne, sys.hB_det]
    simp
  have hcard2 : Nat.card ((Fin 22 → ZMod 7) ⧸ LinearMap.range (Matrix.mulVecLin (B7 sys))) =
      7 ^ (22 - rankMod7 sys.B) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card]
    congr 1
    have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range (Matrix.mulVecLin (B7 sys)))
    rw [Module.finrank_fin_fun] at hsum
    change Module.finrank (ZMod 7) _ = 22 - rankMod7 sys.B
    unfold rankMod7 B7 at *
    omega
  have heq : Nat.card (Matrix.DiscriminantGroup sys.B) =
      Nat.card ((Fin 22 → ZMod 7) ⧸ LinearMap.range (Matrix.mulVecLin (B7 sys))) :=
    Nat.card_congr eQ.toEquiv
  rw [hcard1, hcard2] at heq
  have hsub : 22 - sys.k = 22 - rankMod7 sys.B :=
    Nat.pow_right_injective (by decide : 1 < 7) heq
  have hrB_le : rankMod7 sys.B ≤ 22 := by
    have h1 := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin (B7 sys)))
    rw [Module.finrank_fin_fun] at h1
    exact h1
  have hk_le := sys.hk_le
  omega

/-- Exact duality mod 7: `im(A₇) = ker(B₇)`. -/
theorem range_A7_eq_ker_B7 (sys : Rank22System S) :
    LinearMap.range (Matrix.mulVecLin (A7 sys)) = LinearMap.ker (Matrix.mulVecLin (B7 sys)) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      B7_mul_A7 sys, Matrix.zero_mulVec]
  · have hA_sum := Submodule.finrank_quotient_add_finrank (LinearMap.range (Matrix.mulVecLin (A7 sys)))
    rw [Module.finrank_fin_fun] at hA_sum
    have hqA : Module.finrank (ZMod 7) (DiscSpace sys) = sys.k := finrank_discSpace sys
    change Module.finrank (ZMod 7) (DiscSpace sys) +
        Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (A7 sys))) = 22 at hA_sum
    have hB_sum := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (B7 sys))
    rw [Module.finrank_fin_fun] at hB_sum
    have hrB : Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (B7 sys))) = sys.k :=
      rankMod7_B_eq_k sys
    rw [hqA] at hA_sum
    rw [hrB] at hB_sum
    omega

/-- Gram matrix of `B₇` on any `k`-tuple of vectors `u : Fin k → (Fin 22 → ZMod 7)`. -/
def discGramMat (sys : Rank22System S) (u : Fin sys.k → (Fin 22 → ZMod 7)) :
    Matrix (Fin sys.k) (Fin sys.k) (ZMod 7) :=
  Matrix.of fun i j => u i ⬝ᵥ (B7 sys).mulVec (u j)

/-- For any lift `u : Fin sys.k → (Fin 22 → ZMod 7)` of a `ZMod 7`-basis of `DiscSpace sys`,
`discGramMat sys u` is symmetric and nonsingular over `ZMod 7`. -/
theorem discGramMat_isSymm_and_det_ne_zero (sys : Rank22System S)
    (u : Fin sys.k → (Fin 22 → ZMod 7))
    (hbasis : LinearIndependent (ZMod 7)
      (fun i : Fin sys.k => Submodule.Quotient.mk (p := LinearMap.range (Matrix.mulVecLin (A7 sys))) (u i))) :
    (discGramMat sys u).IsSymm ∧ (discGramMat sys u).det ≠ 0 := by
  let K := LinearMap.range (Matrix.mulVecLin (A7 sys))
  have hB7_sym := B7_isSymm sys
  have hdot_sym : ∀ x y : Fin 22 → ZMod 7, x ⬝ᵥ (B7 sys).mulVec y = y ⬝ᵥ (B7 sys).mulVec x := by
    intro x y
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hB7_sym.eq]
  have hQ_symm : (discGramMat sys u).IsSymm := by
    ext i j
    simp only [discGramMat, Matrix.transpose_apply, Matrix.of_apply]
    exact hdot_sym (u j) (u i)
  refine ⟨hQ_symm, ?_⟩
  by_cases hk0 : sys.k = 0
  · have : IsEmpty (Fin sys.k) := by rw [hk0]; infer_instance
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have : Nonempty (Fin sys.k) := ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
  let bV : Module.Basis (Fin sys.k) (ZMod 7) (DiscSpace sys) :=
    basisOfLinearIndependentOfCardEqFinrank hbasis (by rw [Fintype.card_fin, finrank_discSpace sys])
  intro hdet0
  obtain ⟨c, hc_ne, hQc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let v : Fin 22 → ZMod 7 := ∑ j : Fin sys.k, c j • u j
  have hB7v_u : ∀ i : Fin sys.k, u i ⬝ᵥ (B7 sys).mulVec v = 0 := by
    intro i
    have hi : ((discGramMat sys u).mulVec c) i = 0 := congrFun hQc i
    have hcalc : u i ⬝ᵥ (B7 sys).mulVec v = ((discGramMat sys u).mulVec c) i := by
      calc
        u i ⬝ᵥ (B7 sys).mulVec v
            = u i ⬝ᵥ ∑ j : Fin sys.k, c j • (B7 sys).mulVec (u j) := by
              simp only [v, Matrix.mulVec_sum, Matrix.mulVec_smul]
        _ = ∑ j : Fin sys.k, c j * (u i ⬝ᵥ (B7 sys).mulVec (u j)) := by
              simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
        _ = ((discGramMat sys u).mulVec c) i := by
              simp only [Matrix.mulVec, dotProduct, discGramMat, Matrix.of_apply]
              refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hcalc, hi]
  have hmk_sum : ∀ f : Fin sys.k → ZMod 7,
      Submodule.Quotient.mk (p := K) (∑ i : Fin sys.k, f i • u i) = ∑ i : Fin sys.k, f i • bV i := by
    intro f
    change K.mkQ (∑ i : Fin sys.k, f i • u i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    simp [bV, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hB7v_all : ∀ w : Fin 22 → ZMod 7, w ⬝ᵥ (B7 sys).mulVec v = 0 := by
    intro w
    let d : Fin sys.k → ZMod 7 := bV.repr (Submodule.Quotient.mk w)
    have hmk : Submodule.Quotient.mk (p := K) w =
        Submodule.Quotient.mk (p := K) (∑ i : Fin sys.k, d i • u i) := by
      rw [hmk_sum d]
      exact (bV.sum_repr (Submodule.Quotient.mk (p := K) w)).symm
    have hdiff_mem : w - ∑ i : Fin sys.k, d i • u i ∈ LinearMap.ker (Matrix.mulVecLin (B7 sys)) := by
      rw [← range_A7_eq_ker_B7 sys]
      exact (Submodule.Quotient.eq K).mp hmk
    have hdiff_zero : (B7 sys).mulVec (w - ∑ i : Fin sys.k, d i • u i) = 0 := hdiff_mem
    have hdot_diff : (w - ∑ i : Fin sys.k, d i • u i) ⬝ᵥ (B7 sys).mulVec v = 0 := by
      rw [hdot_sym, hdiff_zero, dotProduct_zero]
    have hdot_sum : (∑ i : Fin sys.k, d i • u i) ⬝ᵥ (B7 sys).mulVec v = 0 := by
      rw [sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_dotProduct, smul_eq_mul, hB7v_u i, mul_zero]
    have hadd : w = (w - ∑ i : Fin sys.k, d i • u i) + ∑ i : Fin sys.k, d i • u i := by abel
    rw [hadd, add_dotProduct, hdot_diff, hdot_sum, add_zero]
  have hv_ker : v ∈ LinearMap.ker (Matrix.mulVecLin (B7 sys)) := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext a
    have ha := hB7v_all (Pi.single a 1)
    simpa [single_dotProduct] using ha
  rw [← range_A7_eq_ker_B7 sys] at hv_ker
  have hmk_v : Submodule.Quotient.mk (p := K) v = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hv_ker
  have hsum_bV : ∑ j : Fin sys.k, c j • bV j = 0 := by
    rw [← hmk_sum c]
    exact hmk_v
  have hc0 : c = 0 := by
    ext j
    exact (Fintype.linearIndependent_iff.mp bV.linearIndependent) c hsum_bV j
  exact hc_ne hc0

/-- Basis-invariance of `chi7 (discGramMat sys u).det`: any two basis lifts give congruent
`k × k` Gram matrices over `ZMod 7`, hence the exact same Legendre symbol `chi7`. -/
theorem chi7_discGramMat_eq (sys : Rank22System S)
    (u v : Fin sys.k → (Fin 22 → ZMod 7))
    (hu : LinearIndependent (ZMod 7)
      (fun i : Fin sys.k => Submodule.Quotient.mk (p := LinearMap.range (Matrix.mulVecLin (A7 sys))) (u i)))
    (hv : LinearIndependent (ZMod 7)
      (fun i : Fin sys.k => Submodule.Quotient.mk (p := LinearMap.range (Matrix.mulVecLin (A7 sys))) (v i))) :
    ConwayLattice.R13Oddity.chi7 (discGramMat sys u).det = ConwayLattice.R13Oddity.chi7 (discGramMat sys v).det := by
  by_cases hk0 : sys.k = 0
  · have : IsEmpty (Fin sys.k) := by rw [hk0]; infer_instance
    rw [Matrix.det_isEmpty, Matrix.det_isEmpty]
  have : Nonempty (Fin sys.k) := ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
  let K := LinearMap.range (Matrix.mulVecLin (A7 sys))
  let bu : Module.Basis (Fin sys.k) (ZMod 7) (DiscSpace sys) :=
    basisOfLinearIndependentOfCardEqFinrank hu (by rw [Fintype.card_fin, finrank_discSpace sys])
  let bv : Module.Basis (Fin sys.k) (ZMod 7) (DiscSpace sys) :=
    basisOfLinearIndependentOfCardEqFinrank hv (by rw [Fintype.card_fin, finrank_discSpace sys])
  let T : Matrix (Fin sys.k) (Fin sys.k) (ZMod 7) := bu.toMatrix bv
  have hT_det : T.det ≠ 0 := by
    have hmul : T * bv.toMatrix bu = 1 := bu.toMatrix_mul_toMatrix_flip bv
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hB7_sym := B7_isSymm sys
  have hdot_sym : ∀ x y : Fin 22 → ZMod 7, x ⬝ᵥ (B7 sys).mulVec y = y ⬝ᵥ (B7 sys).mulVec x := by
    intro x y
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hB7_sym.eq]
  have hv_rel : ∀ j : Fin sys.k, v j - ∑ r : Fin sys.k, T r j • u r ∈
      LinearMap.ker (Matrix.mulVecLin (B7 sys)) := by
    intro j
    rw [← range_A7_eq_ker_B7 sys]
    apply (Submodule.Quotient.eq K).mp
    have h1 : bv j = ∑ r : Fin sys.k, T r j • bu r := by
      have hsr := (bu.sum_repr (bv j)).symm
      rw [hsr]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [T, Module.Basis.toMatrix_apply]
    have h2 : Submodule.Quotient.mk (p := K) (∑ r : Fin sys.k, T r j • u r) =
        ∑ r : Fin sys.k, T r j • bu r := by
      change K.mkQ (∑ r : Fin sys.k, T r j • u r) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul]
      simp [bu, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hbv : Submodule.Quotient.mk (p := K) (v j) = bv j := by
      simp [bv, coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [h2, hbv]
    exact h1
  have hcong : discGramMat sys v = Tᵀ * discGramMat sys u * T := by
    ext i j
    have hvi : (B7 sys).mulVec (v i) = (B7 sys).mulVec (∑ r : Fin sys.k, T r i • u r) := by
      have h0 : (B7 sys).mulVec (v i - ∑ r : Fin sys.k, T r i • u r) = 0 := hv_rel i
      rw [Matrix.mulVec_sub] at h0
      exact sub_eq_zero.mp h0
    have hvj : (B7 sys).mulVec (v j) = (B7 sys).mulVec (∑ s : Fin sys.k, T s j • u s) := by
      have h0 : (B7 sys).mulVec (v j - ∑ s : Fin sys.k, T s j • u s) = 0 := hv_rel j
      rw [Matrix.mulVec_sub] at h0
      exact sub_eq_zero.mp h0
    have hL : (discGramMat sys v) i j =
        (∑ r : Fin sys.k, T r i • u r) ⬝ᵥ (B7 sys).mulVec (∑ s : Fin sys.k, T s j • u s) := by
      change v i ⬝ᵥ (B7 sys).mulVec (v j) = _
      rw [hvj, hdot_sym (v i), hvi, hdot_sym]
    rw [hL, sum_dotProduct]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, discGramMat, Matrix.of_apply,
      Matrix.mulVec_sum, Matrix.mulVec_smul, smul_dotProduct, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  have hdet : (discGramMat sys v).det = (T.det * T.det) * (discGramMat sys u).det := by
    rw [hcong, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hdet, ConwayLattice.R13Oddity.chi7_mul, ConwayLattice.R13Oddity.chi7_sq_of_ne_zero T.det hT_det, one_mul]

end DiscriminantFormF7

/-! ## Section 4. Index-2 Even Sublattice `N₀`, 2-Part × 7-Part Factorization, and Milgram -/

section MilgramApplication

/-- Primitive 7th root of unity `ζ₇ = exp(2π i / 7) ∈ ℂ`. -/
noncomputable def zeta7 : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 7)

lemma zeta7_pow7 : zeta7 ^ 7 = 1 := by
  unfold zeta7
  rw [← Complex.exp_nat_mul]
  have harg : ((7 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 7) = 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_two_pi_mul_I]

lemma zeta7_ne_one : zeta7 ≠ 1 := by
  intro h
  set t : ℝ := 2 * Real.pi / 7 with ht_def
  have him : zeta7.im = Real.sin t := by
    unfold zeta7
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 7 = (t : ℂ) * Complex.I by
      rw [ht_def]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (by rw [ht_def]; positivity) (by rw [ht_def]; linarith [Real.pi_pos])
  rw [h, Complex.one_im] at him
  linarith

lemma zeta7_sum0 :
    1 + zeta7 + zeta7 ^ 2 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 5 + zeta7 ^ 6 = 0 := by
  have hmul : (1 - zeta7) * (1 + zeta7 + zeta7 ^ 2 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 5 + zeta7 ^ 6) = 0 := by
    have h7 := zeta7_pow7
    linear_combination -h7
  have hne : (1 - zeta7 : ℂ) ≠ 0 := sub_ne_zero.mpr zeta7_ne_one.symm
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma root7_zeta7 : ConwayLattice.R13Oddity.Root7 zeta7 := ⟨zeta7_pow7, zeta7_sum0⟩

lemma exp_two_pi_I_div7_eq_e7 (z : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / 7) =
      ConwayLattice.R13Oddity.e7 zeta7 (z : ZMod 7) := by
  unfold ConwayLattice.R13Oddity.e7 zeta7
  rw [← Complex.exp_nat_mul]
  have hmod : (7 : ℤ) ∣ z - (((z : ZMod 7).val : ℕ) : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    simp
  obtain ⟨q, hq⟩ := hmod
  have hz : z = (((z : ZMod 7).val : ℕ) : ℤ) + 7 * q := by linarith
  have hperiod : Complex.exp ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I q
  conv_lhs => rw [hz]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (((((z : ZMod 7).val : ℕ) : ℤ) + 7 * q : ℤ) : ℂ) / 7 =
      (((z : ZMod 7).val : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 7) +
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, hperiod, mul_one]

/-- Helper: `exp(π i * k) = -1` for any odd integer `k`. -/
private lemma exp_pi_mul_I_mul_odd {k : ℤ} (hk : ¬ Even k) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ)) = -1 := by
  obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp hk
  have hperiod : Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I m
  rw [show (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) =
      (Real.pi : ℂ) * Complex.I + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, hperiod, mul_one]

/-- Helper: `exp(π i * z / 4) = I` when `z % 8 = 2`. -/
private lemma exp_pi_I_div4_of_mod8_eq2 {z : ℤ} (hz : z % 8 = 2) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (z : ℂ) / 4) = Complex.I := by
  have hdiv : z = 8 * (z / 8) + 2 := by omega
  have hperiod : Complex.exp (((z / 8 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I (z / 8)
  have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hdiv]
  have harg : (Real.pi : ℂ) * Complex.I * ((8 * (z / 8) + 2 : ℤ) : ℂ) / 4 =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + ((z / 8 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, hpi2, hperiod, mul_one]

/-- Helper: `exp(22 * π * i / 4) = -I`. -/
private lemma exp_22_pi_I_div4 :
    Complex.exp (((22 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I / 4) = -Complex.I := by
  have hperiod : Complex.exp (((2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I 2
  have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have harg : ((22 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I / 4 =
      ((Real.pi : ℂ) * Complex.I) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I +
        ((2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, hpi2, hperiod]
  ring

/-- Core Milgram phase theorem for any `Rank22System S` and any basis lift `u` of `DiscSpace sys`:
`sys.k % 2 = 0 ∧ ConwayLattice.R13Oddity.chi7 (discGramMat sys u).det = (-1) ^ (sys.k / 2 + 1)`. -/
theorem milgram_phase_of_rank22System {S : Fin 42 → Fin 42 → ℤ} (sys : Rank22System S)
    (u : Fin sys.k → (Fin 22 → ZMod 7))
    (hu : LinearIndependent (ZMod 7)
      (fun i : Fin sys.k => Submodule.Quotient.mk (p := LinearMap.range (Matrix.mulVecLin (A7 sys))) (u i))) :
    sys.k % 2 = 0 ∧ ConwayLattice.R13Oddity.chi7 (discGramMat sys u).det = (-1) ^ (sys.k / 2 + 1) := by
  classical
  let A := sys.A
  let B := sys.B
  let w := sys.w
  have hA_sym := sys.hA_symm
  have hA_pos := sys.hA_pos
  have hA_det := sys.hA_det
  have hA_det_ne : A.det ≠ 0 := by rw [hA_det]; positivity
  have hsym_dot : ∀ x y : Fin 22 → ℤ, x ⬝ᵥ A.mulVec y = y ⬝ᵥ A.mulVec x := fun x y => by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hA_sym.eq]
  obtain ⟨i₀, hi₀_odd⟩ := sys.hA_odd
  -- Step 1: Index-2 even sublattice matrix `P` (`det P = 2`) and `A₀ = Pᵀ * A * P`.
  let P : Matrix (Fin 22) (Fin 22) ℤ := Matrix.of fun i j =>
    if j = i₀ then (if i = i₀ then 2 else 0)
    else if i = j then 1
    else if i = i₀ then (if Even (A j j) then 0 else 1)
    else 0
  have hP_det : P.det = 2 := by
    rw [Matrix.det_apply]
    have hterm_zero : ∀ σ : Equiv.Perm (Fin 22), σ ≠ 1 →
        Equiv.Perm.sign σ • ∏ i : Fin 22, P (σ i) i = 0 := by
      intro σ hσ
      by_contra hne
      have hprod_ne : ∏ i : Fin 22, P (σ i) i ≠ 0 := by
        intro h0; rw [h0, smul_zero] at hne; exact hne rfl
      have hfac : ∀ j : Fin 22, P (σ j) j ≠ 0 := fun j =>
        Finset.prod_ne_zero_iff.mp hprod_ne j (Finset.mem_univ j)
      have hσi₀ : σ i₀ = i₀ := by
        have h0 := hfac i₀
        dsimp only [P, Matrix.of_apply] at h0
        rw [if_pos rfl] at h0
        by_contra hneq; rw [if_neg hneq] at h0; exact h0 rfl
      have hσ_all : ∀ j : Fin 22, σ j = j := by
        intro j
        by_cases hj : j = i₀
        · subst hj; exact hσi₀
        · have h0 := hfac j
          dsimp only [P, Matrix.of_apply] at h0
          rw [if_neg hj] at h0
          by_contra hneq
          rw [if_neg hneq] at h0
          by_cases hsi : σ j = i₀
          · exact hj (σ.injective (hsi.trans hσi₀.symm))
          · rw [if_neg hsi] at h0; exact h0 rfl
      exact hσ (Equiv.ext hσ_all)
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 22)) (fun σ _ hσ => hterm_zero σ hσ)
      (fun h => (h (Finset.mem_univ 1)).elim)]
    simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single i₀]
    · simp [P]
    · intro j _ hj; simp [P, hj]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  have hP_det_ne : P.det ≠ 0 := by omega
  set A₀ : Matrix (Fin 22) (Fin 22) ℤ := Pᵀ * A * P
  have hA₀_det : A₀.det = 4 * A.det := by
    simp only [A₀, Matrix.det_mul, Matrix.det_transpose, hP_det]
    ring
  have hA₀_det_ne : A₀.det ≠ 0 := by rw [hA₀_det]; exact mul_ne_zero (by decide) hA_det_ne
  have hA₀_sym : A₀.IsSymm := by
    rw [Matrix.IsSymm, show A₀ = Pᵀ * A * P from rfl, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA_sym.eq, ← Matrix.mul_assoc]
  have hA₀_pos : ∀ v : Fin 22 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A₀.mulVec v := by
    intro v hv
    have hPv_ne : P.mulVec v ≠ 0 := by
      intro h0; apply hv
      exact Matrix.mulVec_injective_of_det_ne_zero hP_det_ne
        (by simpa [Matrix.mulVecLin_apply] using h0)
    have hval : v ⬝ᵥ A₀.mulVec v = P.mulVec v ⬝ᵥ A.mulVec (P.mulVec v) := by
      simp only [A₀, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec v Pᵀ, Matrix.vecMul_transpose]
    rw [hval]
    exact hA_pos _ hPv_ne
  have hP_col : ∀ j : Fin 22,
      P.mulVec (Pi.single j 1) =
        if j = i₀ then (2 : ℤ) • Pi.single i₀ 1
        else Pi.single j 1 + (if Even (A j j) then (0 : ℤ) else 1) • Pi.single i₀ 1 := by
    intro j; ext i
    have hcol_ij : (P.mulVec (Pi.single j 1)) i = P i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol_ij]; dsimp only [P, Matrix.of_apply]
    by_cases hj : j = i₀
    · subst hj; simp only [ite_true, Pi.smul_apply, Pi.single_apply, smul_eq_mul]; split_ifs <;> ring
    · simp only [hj, ite_false, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl, if_neg hj, mul_zero, add_zero]
      · rw [if_neg hij, if_neg hij, zero_add]
        by_cases hii₀ : i = i₀
        · subst hii₀; simp
        · rw [if_neg hii₀, if_neg hii₀, mul_zero]
  have hA₀_even : ∀ j : Fin 22, Even (A₀ j j) := by
    intro j
    have hval : A₀ j j = P.mulVec (Pi.single j 1) ⬝ᵥ A.mulVec (P.mulVec (Pi.single j 1)) := by
      have h1 : A₀ j j = Pi.single j 1 ⬝ᵥ A₀.mulVec (Pi.single j 1) := by simp [Matrix.mulVec_single]
      rw [h1, show A₀ = Pᵀ * A * P from rfl, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (Pi.single j 1) Pᵀ, Matrix.vecMul_transpose]
    rw [hval, hP_col j]
    by_cases hj : j = i₀
    · rw [if_pos hj, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact ⟨2 * (Pi.single i₀ (1 : ℤ) ⬝ᵥ A.mulVec (Pi.single i₀ 1)), by ring⟩
    · rw [if_neg hj]
      by_cases hev : Even (A j j)
      · rw [if_pos hev, zero_smul, add_zero]; simpa [Matrix.mulVec_single] using hev
      · rw [if_neg hev, one_smul, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          hsym_dot (Pi.single i₀ 1) (Pi.single j 1)]
        have hd1 : Pi.single j (1 : ℤ) ⬝ᵥ A.mulVec (Pi.single j 1) = A j j := by simp [Matrix.mulVec_single]
        have hd2 : Pi.single i₀ (1 : ℤ) ⬝ᵥ A.mulVec (Pi.single i₀ 1) = A i₀ i₀ := by simp [Matrix.mulVec_single]
        rw [hd1, hd2]
        obtain ⟨a, ha⟩ := Int.not_even_iff_odd.mp hev
        obtain ⟨b, hb⟩ := Int.not_even_iff_odd.mp hi₀_odd
        exact ⟨a + b + 1 + (Pi.single j (1 : ℤ) ⬝ᵥ A.mulVec (Pi.single i₀ 1)), by linarith⟩
  -- Step 2: Explicit adjugate congruence `P * A₀.adjugate * Pᵀ = 4 • A.adjugate` and dot identity.
  have hA₀adj_congr : P * A₀.adjugate * Pᵀ = (4 : ℤ) • A.adjugate := by
    have h := Matrix.mul_adjugate_mul_transpose_of_congr A P hA_det_ne hP_det_ne
    rw [hP_det] at h
    simpa using h
  have hdot_PT : ∀ x y : Fin 22 → ℤ,
      Pᵀ.mulVec x ⬝ᵥ A₀.adjugate.mulVec (Pᵀ.mulVec y) = 4 * (x ⬝ᵥ A.adjugate.mulVec y) := by
    intro x y
    have hPT : Pᵀ.mulVec x = x ᵥ* P := by
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    calc
      Pᵀ.mulVec x ⬝ᵥ A₀.adjugate.mulVec (Pᵀ.mulVec y)
          = (x ᵥ* P) ⬝ᵥ A₀.adjugate.mulVec (Pᵀ.mulVec y) := by rw [hPT]
      _ = x ⬝ᵥ P.mulVec (A₀.adjugate.mulVec (Pᵀ.mulVec y)) := (Matrix.dotProduct_mulVec x P _).symm
      _ = x ⬝ᵥ (P * A₀.adjugate * Pᵀ).mulVec y := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = x ⬝ᵥ ((4 : ℤ) • A.adjugate).mulVec y := by rw [hA₀adj_congr]
      _ = 4 * (x ⬝ᵥ A.adjugate.mulVec y) := by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  -- Step 3: The 4 elements `q 0, q 1, q 2, q 3` of the 2-part of `discGroup A₀`.
  have hPAw_even : ∀ j : Fin 22, 2 ∣ (Pᵀ.mulVec (A.mulVec w)) j := by
    intro j
    have hdot : (Pᵀ.mulVec (A.mulVec w)) j = w ⬝ᵥ A.mulVec (P.mulVec (Pi.single j 1)) := by
      rw [hsym_dot]
      have h1 : (Pᵀ.mulVec (A.mulVec w)) j = Pi.single j 1 ⬝ᵥ Pᵀ.mulVec (A.mulVec w) := by simp
      rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hmod := sys.hw_char (P.mulVec (Pi.single j 1))
    have hBj : P.mulVec (Pi.single j 1) ⬝ᵥ A.mulVec (P.mulVec (Pi.single j 1)) = A₀ j j := by
      have h1 : A₀ j j = Pi.single j 1 ⬝ᵥ A₀.mulVec (Pi.single j 1) := by simp [Matrix.mulVec_single]
      rw [h1, show A₀ = Pᵀ * A * P from rfl, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (Pi.single j 1) Pᵀ, Matrix.vecMul_transpose]
    obtain ⟨t, ht⟩ := hA₀_even j
    rw [hdot]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [← hmod, hBj, ht]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [show (t : ZMod 2) + (t : ZMod 2) = 2 * (t : ZMod 2) by ring, h2, zero_mul]
  let z₀ : Fin 22 → ℤ := 0
  let z₁ : Fin 22 → ℤ := Pᵀ.mulVec (A.mulVec (Pi.single i₀ 1))
  let z₂ : Fin 22 → ℤ := fun j => (Pᵀ.mulVec (A.mulVec w)) j / 2
  let z₃ : Fin 22 → ℤ := z₁ + z₂
  have hz₂_two : (2 : ℤ) • z₂ = Pᵀ.mulVec (A.mulVec w) := by
    ext j; simp only [z₂, Pi.smul_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel' (hPAw_even j)
  let _ : Fintype (Matrix.DiscriminantGroup A₀) := @Fintype.ofFinite _ (Matrix.finite_discriminantGroup A₀ hA₀_det_ne)
  let _ : Fintype (Matrix.DiscriminantGroup A) := @Fintype.ofFinite _ (Matrix.finite_discriminantGroup A hA_det_ne)
  let q₀ : Matrix.DiscriminantGroup A₀ := Submodule.Quotient.mk z₀
  let q₁ : Matrix.DiscriminantGroup A₀ := Submodule.Quotient.mk z₁
  let q₂ : Matrix.DiscriminantGroup A₀ := Submodule.Quotient.mk z₂
  let q₃ : Matrix.DiscriminantGroup A₀ := Submodule.Quotient.mk z₃
  have hval0 : Matrix.discChar A₀ q₀ = 1 := by
    change Matrix.discChar A₀ 0 = 1
    exact Matrix.discChar_zero hA₀_sym hA₀_even hA₀_det_ne
  have hval1 : Matrix.discChar A₀ q₁ = -1 := by
    rw [Matrix.discChar_mk hA₀_sym hA₀_even hA₀_det_ne]
    unfold Matrix.discQuadVal
    have hq1 : z₁ ⬝ᵥ A₀.adjugate.mulVec z₁ = 4 * A.det * A i₀ i₀ := by
      dsimp only [z₁]
      rw [hdot_PT, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, dotProduct_comm]
      have hdiag : Pi.single i₀ (1 : ℤ) ⬝ᵥ A.mulVec (Pi.single i₀ 1) = A i₀ i₀ := by
        simp [Matrix.mulVec_single]
      rw [hdiag]; ring
    rw [hq1, hA₀_det]
    have hAC : (A.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hA_det_ne
    have harg : (Real.pi : ℂ) * Complex.I * ((4 * A.det * A i₀ i₀ : ℤ) : ℂ) / ((4 * A.det : ℤ) : ℂ) =
        (Real.pi : ℂ) * Complex.I * (A i₀ i₀ : ℂ) := by
      simp only [Int.cast_mul, Int.cast_ofNat]
      field_simp [hAC]
    rw [harg]
    exact exp_pi_mul_I_mul_odd hi₀_odd
  have hval2 : Matrix.discChar A₀ q₂ = Complex.I := by
    rw [Matrix.discChar_mk hA₀_sym hA₀_even hA₀_det_ne]
    unfold Matrix.discQuadVal
    have hq2 : z₂ ⬝ᵥ A₀.adjugate.mulVec z₂ = A.det * (w ⬝ᵥ A.mulVec w) := by
      have h4 : 4 * (z₂ ⬝ᵥ A₀.adjugate.mulVec z₂) = 4 * (A.det * (w ⬝ᵥ A.mulVec w)) := by
        calc
          4 * (z₂ ⬝ᵥ A₀.adjugate.mulVec z₂)
              = ((2 : ℤ) • z₂) ⬝ᵥ A₀.adjugate.mulVec ((2 : ℤ) • z₂) := by
                rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
                ring
          _ = Pᵀ.mulVec (A.mulVec w) ⬝ᵥ A₀.adjugate.mulVec (Pᵀ.mulVec (A.mulVec w)) := by
                rw [hz₂_two]
          _ = 4 * (A.mulVec w ⬝ᵥ A.adjugate.mulVec (A.mulVec w)) := hdot_PT _ _
          _ = 4 * (A.det * (w ⬝ᵥ A.mulVec w)) := by
                rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
                  dotProduct_smul, smul_eq_mul, dotProduct_comm]
      linarith
    rw [hq2, hA₀_det]
    have hAC : (A.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hA_det_ne
    have harg : (Real.pi : ℂ) * Complex.I * ((A.det * (w ⬝ᵥ A.mulVec w) : ℤ) : ℂ) / ((4 * A.det : ℤ) : ℂ) =
        (Real.pi : ℂ) * Complex.I * ((w ⬝ᵥ A.mulVec w : ℤ) : ℂ) / 4 := by
      simp only [Int.cast_mul, Int.cast_ofNat]
      field_simp [hAC]
    rw [harg]
    exact exp_pi_I_div4_of_mod8_eq2 sys.hw_norm_mod8
  have hval3 : Matrix.discChar A₀ q₃ = Complex.I := by
    have hq3_eq : q₃ = q₁ + q₂ := (Submodule.Quotient.mk_add (Matrix.discSubmodule A₀)).symm
    rw [hq3_eq, Matrix.discChar_add hA₀_sym hA₀_even hA₀_det_ne, hval1, hval2]
    have hbil : Matrix.discBilin A₀ q₁ q₂ = -1 := by
      rw [Matrix.discBilin_mk hA₀_sym hA₀_det_ne]
      unfold Matrix.discBilinVal
      have h12 : z₁ ⬝ᵥ A₀.adjugate.mulVec z₂ = 2 * A.det * (w ⬝ᵥ A.mulVec (Pi.single i₀ 1)) := by
        have h2 : 2 * (z₁ ⬝ᵥ A₀.adjugate.mulVec z₂) =
            4 * A.det * (w ⬝ᵥ A.mulVec (Pi.single i₀ 1)) := by
          calc
            2 * (z₁ ⬝ᵥ A₀.adjugate.mulVec z₂)
                = z₁ ⬝ᵥ A₀.adjugate.mulVec ((2 : ℤ) • z₂) := by
                  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
            _ = Pᵀ.mulVec (A.mulVec (Pi.single i₀ 1)) ⬝ᵥ
                  A₀.adjugate.mulVec (Pᵀ.mulVec (A.mulVec w)) := by
                  dsimp only [z₁]; rw [hz₂_two]
            _ = 4 * (A.mulVec (Pi.single i₀ 1) ⬝ᵥ A.adjugate.mulVec (A.mulVec w)) := hdot_PT _ _
            _ = 4 * A.det * (w ⬝ᵥ A.mulVec (Pi.single i₀ 1)) := by
                  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
                    dotProduct_smul, smul_eq_mul, dotProduct_comm]
                  ring
        linarith
      have hodd_w : ¬ Even (w ⬝ᵥ A.mulVec (Pi.single i₀ 1)) := by
        intro hev
        obtain ⟨t, ht⟩ := hev
        have hmod := sys.hw_char (Pi.single i₀ 1)
        have hdiag : Pi.single i₀ (1 : ℤ) ⬝ᵥ A.mulVec (Pi.single i₀ 1) = A i₀ i₀ := by
          simp [Matrix.mulVec_single]
        rw [hdiag, ht] at hmod
        have hzero : ((A i₀ i₀ : ℤ) : ZMod 2) = 0 := by
          rw [hmod]; push_cast
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [show (t : ZMod 2) + (t : ZMod 2) = 2 * (t : ZMod 2) by ring, h2, zero_mul]
        exact hi₀_odd (even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hzero))
      rw [h12, hA₀_det]
      have hAC : (A.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hA_det_ne
      have harg : 2 * (Real.pi : ℂ) * Complex.I *
          ((2 * A.det * (w ⬝ᵥ A.mulVec (Pi.single i₀ 1)) : ℤ) : ℂ) / ((4 * A.det : ℤ) : ℂ) =
          (Real.pi : ℂ) * Complex.I * ((w ⬝ᵥ A.mulVec (Pi.single i₀ 1) : ℤ) : ℂ) := by
        simp only [Int.cast_mul, Int.cast_ofNat]
        field_simp [hAC]
        ring
      rw [harg]
      exact exp_pi_mul_I_mul_odd hodd_w
    rw [hbil]; ring
  -- 2-torsion of `q₀, q₁, q₂, q₃`.
  have h2q₀ : (2 : ℤ) • q₀ = 0 := by change (2 : ℤ) • (0 : Matrix.DiscriminantGroup A₀) = 0; simp
  have h2q₁ : (2 : ℤ) • q₁ = 0 := by
    change Submodule.Quotient.mk (p := Matrix.discSubmodule A₀) ((2 : ℤ) • z₁) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨Pi.single i₀ 1, ?_⟩
    simp only [Matrix.mulVecLin_apply, A₀, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hP_col i₀,
      ite_true, Matrix.mulVec_smul, z₁]
  have hw_in_P : ∃ uP : Fin 22 → ℤ, P.mulVec uP = w := by
    let s : ℤ := ∑ j ∈ Finset.univ.erase i₀, (if Even (A j j) then (0 : ℤ) else 1) * w j
    have h2_div : (2 : ℤ) ∣ w i₀ - s := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      have hw_even : ((w ⬝ᵥ A.mulVec w : ℤ) : ZMod 2) = 0 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
        have hm : (w ⬝ᵥ A.mulVec w) % 8 = 2 := sys.hw_norm_mod8
        exact ⟨(w ⬝ᵥ A.mulVec w) / 2, by omega⟩
      have hquad_diag : ((w ⬝ᵥ A.mulVec w : ℤ) : ZMod 2) =
          ∑ j : Fin 22, ((A j j : ℤ) : ZMod 2) * (w j : ZMod 2) := by
        have h1 : w ⬝ᵥ A.mulVec w = ∑ a : Fin 22, ∑ b : Fin 22, w a * A a b * w b := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [h1]
        push_cast
        exact ConwayLattice.R13Oddity.quad_mod2_eq_diag (fun a b => (A a b : ZMod 2)) (fun a b => by
          have := congrFun (congrFun hA_sym.eq b) a
          simpa [Matrix.transpose_apply] using congrArg (Int.cast : ℤ → ZMod 2) this)
          (fun a => (w a : ZMod 2))
      have hAjj_mod2 : ∀ j : Fin 22,
          ((A j j : ℤ) : ZMod 2) = ((if Even (A j j) then (0 : ℤ) else 1 : ℤ) : ZMod 2) := by
        intro j
        by_cases hev : Even (A j j)
        · rw [if_pos hev]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (even_iff_two_dvd.mp hev)
        · rw [if_neg hev]
          obtain ⟨m, hm⟩ := Int.not_even_iff_odd.mp hev
          rw [hm]; push_cast
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [h2, zero_mul, zero_add]
      have hsum_eq : ∑ j : Fin 22, ((A j j : ℤ) : ZMod 2) * (w j : ZMod 2) =
          ((w i₀ : ℤ) : ZMod 2) + (s : ZMod 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        congr 1
        · rw [hAjj_mod2 i₀, if_neg hi₀_odd]; simp
        · simp only [s, Int.cast_sum, Int.cast_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [hAjj_mod2 j]
      have hsub_add : ((w i₀ - s : ℤ) : ZMod 2) = ((w i₀ : ℤ) : ZMod 2) + (s : ZMod 2) := by
        push_cast
        have hneg : -(s : ZMod 2) = (s : ZMod 2) := by
          have h2 : (2 : ZMod 2) = 0 := rfl
          linear_combination -(s : ZMod 2) * h2
        rw [sub_eq_add_neg, hneg]
      rw [hsub_add, ← hsum_eq, ← hquad_diag, hw_even]
    let uP : Fin 22 → ℤ := fun j => if j = i₀ then (w i₀ - s) / 2 else w j
    refine ⟨uP, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply]
    by_cases hi : i = i₀
    · rw [hi]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hterm0 :
          (if i₀ = i₀ then if i₀ = i₀ then (2 : ℤ) else 0
            else if i₀ = i₀ then 1 else if i₀ = i₀ then if Even (A i₀ i₀) then 0 else 1 else 0) *
            uP i₀ = w i₀ - s := by
        simp only [ite_true, uP]
        exact Int.mul_ediv_cancel' h2_div
      have hrest : ∑ j ∈ Finset.univ.erase i₀,
          (if j = i₀ then if i₀ = i₀ then (2 : ℤ) else 0
            else if i₀ = j then 1 else if i₀ = i₀ then if Even (A j j) then 0 else 1 else 0) *
            uP j = s := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        simp [hjne, hjne.symm, uP]
      rw [hterm0, hrest]
      ring
    · rw [Finset.sum_eq_single i]
      · simp [hi, uP]
      · intro j _ hji
        by_cases hj : j = i₀
        · simp [hj, hi]
        · simp [hj, hji.symm, hi]
      · intro h; exact (h (Finset.mem_univ i)).elim
  have h2q₂ : (2 : ℤ) • q₂ = 0 := by
    obtain ⟨uP, huP⟩ := hw_in_P
    change Submodule.Quotient.mk (p := Matrix.discSubmodule A₀) ((2 : ℤ) • z₂) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨uP, ?_⟩
    simp only [Matrix.mulVecLin_apply, A₀, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, huP, hz₂_two]
  have h2q₃ : (2 : ℤ) • q₃ = 0 := by
    have hq3_eq : q₃ = q₁ + q₂ := (Submodule.Quotient.mk_add (Matrix.discSubmodule A₀)).symm
    rw [hq3_eq, smul_add, h2q₁, h2q₂, add_zero]
  -- Pairwise distinctness of `q₀, q₁, q₂, q₃` (via `Hp = range(Pᵀ)/range(A₀)`).
  let L_Hp : Submodule ℤ (Fin 22 → ℤ) := LinearMap.range (Matrix.mulVecLin Pᵀ)
  let Hp : AddSubgroup (Matrix.DiscriminantGroup A₀) :=
    (L_Hp.map (Submodule.mkQ (Matrix.discSubmodule A₀))).toAddSubgroup
  have hq0_in : q₀ ∈ Hp := Hp.zero_mem
  have hq1_in : q₁ ∈ Hp := ⟨z₁, ⟨A.mulVec (Pi.single i₀ 1), rfl⟩, rfl⟩
  have hq2_notin : q₂ ∉ Hp := by
    rintro ⟨_, ⟨u', rfl⟩, hqu⟩
    obtain ⟨v', hv'⟩ := (Submodule.Quotient.eq (Matrix.discSubmodule A₀)).mp hqu.symm
    have hz2_eq : z₂ = Pᵀ.mulVec (u' + (A * P).mulVec v') := by
      have hv'' : A₀.mulVec v' = z₂ - Pᵀ.mulVec u' := hv'
      have h1 : z₂ = Pᵀ.mulVec u' + (Pᵀ * A * P).mulVec v' := eq_add_of_sub_eq' hv''.symm
      rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
    have h2z2 : Pᵀ.mulVec (A.mulVec w) = Pᵀ.mulVec ((2 : ℤ) • (u' + (A * P).mulVec v')) := by
      rw [← hz₂_two, hz2_eq, Matrix.mulVec_smul]
    have hPT_det : Pᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hAw : A.mulVec w = (2 : ℤ) • (u' + (A * P).mulVec v') :=
      Matrix.mulVec_injective_of_det_ne_zero hPT_det h2z2
    have hi0_even : Even ((A.mulVec w) i₀) := by
      rw [hAw]; simp only [Pi.smul_apply, smul_eq_mul]; exact even_two_mul _
    have hmod := sys.hw_char (Pi.single i₀ 1)
    have hdiag : Pi.single i₀ (1 : ℤ) ⬝ᵥ A.mulVec (Pi.single i₀ 1) = A i₀ i₀ := by
      simp [Matrix.mulVec_single]
    have hdot : w ⬝ᵥ A.mulVec (Pi.single i₀ 1) = (A.mulVec w) i₀ := by
      rw [hsym_dot, dotProduct_comm, dotProduct_single, mul_one]
    rw [hdiag, hdot] at hmod
    obtain ⟨t, ht⟩ := hi0_even
    have hzero : ((A i₀ i₀ : ℤ) : ZMod 2) = 0 := by
      rw [hmod, ht]; push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [show (t : ZMod 2) + (t : ZMod 2) = 2 * (t : ZMod 2) by ring, h2, zero_mul]
    exact hi₀_odd (even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hzero))
  have hq3_notin : q₃ ∉ Hp := by
    intro h3
    have hq3_eq : q₃ = q₁ + q₂ := (Submodule.Quotient.mk_add (Matrix.discSubmodule A₀)).symm
    rw [hq3_eq] at h3
    have h2 : q₂ ∈ Hp := by have := Hp.sub_mem h3 hq1_in; rwa [add_sub_cancel_left] at this
    exact hq2_notin h2
  have h01 : q₀ ≠ q₁ := fun h => by
    have hv := congrArg (Matrix.discChar A₀) h
    rw [hval0, hval1] at hv; norm_num at hv
  have h02 : q₀ ≠ q₂ := fun h => hq2_notin (h ▸ hq0_in)
  have h03 : q₀ ≠ q₃ := fun h => hq3_notin (h ▸ hq0_in)
  have h12 : q₁ ≠ q₂ := fun h => hq2_notin (h ▸ hq1_in)
  have h13 : q₁ ≠ q₃ := fun h => hq3_notin (h ▸ hq1_in)
  have h23 : q₂ ≠ q₃ := fun h => by
    have hq3_eq : q₃ = q₁ + q₂ := (Submodule.Quotient.mk_add (Matrix.discSubmodule A₀)).symm
    rw [hq3_eq] at h
    exact h01 (add_right_cancel (b := q₂) (by simpa using h.symm : q₁ + q₂ = 0 + q₂)).symm
  let q : Fin 4 → Matrix.DiscriminantGroup A₀ := ![q₀, q₁, q₂, q₃]
  have hq_inj : Function.Injective q := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [q] at hab ⊢
    · exact absurd hab h01
    · exact absurd hab h02
    · exact absurd hab h03
    · exact absurd hab.symm h01
    · exact absurd hab h12
    · exact absurd hab h13
    · exact absurd hab.symm h02
    · exact absurd hab.symm h12
    · exact absurd hab h23
    · exact absurd hab.symm h03
    · exact absurd hab.symm h13
    · exact absurd hab.symm h23
  have h2q : ∀ a : Fin 4, (2 : ℤ) • q a = 0 := by
    intro a; fin_cases a <;> simp [q, h2q₀, h2q₁, h2q₂, h2q₃]
  -- Step 4: The 7-part embedding `j₇ : discGroup A →ₗ[ℤ] discGroup A₀`, `mk y ↦ mk (2 • Pᵀ *ᵥ y)`.
  let j7_lin : (Fin 22 → ℤ) →ₗ[ℤ] Matrix.DiscriminantGroup A₀ :=
    (Submodule.mkQ (Matrix.discSubmodule A₀)).comp
      ((2 : ℤ) • Matrix.mulVecLin Pᵀ)
  have hker_j7 : Matrix.discSubmodule A ≤ LinearMap.ker j7_lin := by
    rintro _ ⟨v, rfl⟩
    change Submodule.Quotient.mk (p := Matrix.discSubmodule A₀)
      ((2 : ℤ) • Pᵀ.mulVec (A.mulVec v)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨P.adjugate.mulVec v, ?_⟩
    simp only [Matrix.mulVecLin_apply, A₀, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    have hP2 : P.mulVec (P.adjugate.mulVec v) = (2 : ℤ) • v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hP_det, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hP2, Matrix.mulVec_smul, Matrix.mulVec_smul]
  let j₇ : Matrix.DiscriminantGroup A →ₗ[ℤ] Matrix.DiscriminantGroup A₀ :=
    Submodule.liftQ (Matrix.discSubmodule A) j7_lin hker_j7
  have hAB' : A * B = (7 : ℤ) • 1 := sys.hAB
  have h7_discA : ∀ y : Matrix.DiscriminantGroup A, (7 : ℤ) • y = 0 := by
    intro y
    induction y using Submodule.Quotient.induction_on with | _ y =>
    change Submodule.Quotient.mk (p := Matrix.discSubmodule A) ((7 : ℤ) • y) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨B.mulVec y, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAB', Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hj7_inj : Function.Injective j₇ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    induction y using Submodule.Quotient.induction_on with | _ y =>
    have hmem : (2 : ℤ) • Pᵀ.mulVec y ∈ Matrix.discSubmodule A₀ :=
      (Submodule.Quotient.mk_eq_zero (Matrix.discSubmodule A₀)).mp hy
    obtain ⟨v, hv⟩ := hmem
    have hPT_det : Pᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have h2y : (2 : ℤ) • y = A.mulVec (P.mulVec v) := by
      apply Matrix.mulVec_injective_of_det_ne_zero hPT_det
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact hv.symm
    have h2y_zero : (2 : ℤ) • Submodule.Quotient.mk (p := Matrix.discSubmodule A) y = 0 := by
      change Submodule.Quotient.mk (p := Matrix.discSubmodule A) ((2 : ℤ) • y) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨P.mulVec v, h2y.symm⟩
    have h7y_zero := h7_discA (Submodule.Quotient.mk y)
    have hcomb : Submodule.Quotient.mk (p := Matrix.discSubmodule A) y =
        (7 : ℤ) • Submodule.Quotient.mk y - (3 : ℤ) • ((2 : ℤ) • Submodule.Quotient.mk y) := by
      rw [smul_smul]; norm_num; module
    rw [hcomb, h7y_zero, h2y_zero, smul_zero, sub_zero]
  -- Helper: `(A *ᵥ x) ⬝ᵥ (A.adjugate *ᵥ y) = A.det * (x ⬝ᵥ y)`.
  have hdot_A_adj : ∀ x y : Fin 22 → ℤ,
      A.mulVec x ⬝ᵥ A.adjugate.mulVec y = A.det * (x ⬝ᵥ y) := by
    intro x y
    calc
      A.mulVec x ⬝ᵥ A.adjugate.mulVec y
          = (x ᵥ* Aᵀ) ⬝ᵥ A.adjugate.mulVec y := by rw [Matrix.vecMul_transpose]
      _ = x ⬝ᵥ (A * A.adjugate).mulVec y := by
            rw [hA_sym.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = A.det * (x ⬝ᵥ y) := by
            rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
              smul_eq_mul]
  -- Orthogonality: `discBilin A₀ (q a) (j₇ y) = 1`.
  have horth : ∀ (a : Fin 4) (y : Matrix.DiscriminantGroup A),
      Matrix.discBilin A₀ (q a) (j₇ y) = 1 := by
    intro a y
    induction y using Submodule.Quotient.induction_on with | _ y =>
    have hjy : j₇ (Submodule.Quotient.mk y) =
        Submodule.Quotient.mk (p := Matrix.discSubmodule A₀) ((2 : ℤ) • Pᵀ.mulVec y) := rfl
    rw [hjy]
    have hbil1 : Matrix.discBilin A₀ q₁
        (Submodule.Quotient.mk ((2 : ℤ) • Pᵀ.mulVec y)) = 1 := by
      rw [Matrix.discBilin_mk hA₀_sym hA₀_det_ne]
      unfold Matrix.discBilinVal
      have hdot : z₁ ⬝ᵥ A₀.adjugate.mulVec ((2 : ℤ) • Pᵀ.mulVec y) =
          8 * A.det * (Pi.single i₀ (1 : ℤ) ⬝ᵥ y) := by
        dsimp only [z₁]
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hdot_PT, hdot_A_adj]
        ring
      rw [hdot, hA₀_det]
      have hAC : (A.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hA_det_ne
      have harg : 2 * (Real.pi : ℂ) * Complex.I *
          ((8 * A.det * (Pi.single i₀ (1 : ℤ) ⬝ᵥ y) : ℤ) : ℂ) / ((4 * A.det : ℤ) : ℂ) =
          (((2 * (Pi.single i₀ (1 : ℤ) ⬝ᵥ y) : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [Int.cast_mul, Int.cast_ofNat]
        field_simp [hAC]; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have hbil2 : Matrix.discBilin A₀ q₂
        (Submodule.Quotient.mk ((2 : ℤ) • Pᵀ.mulVec y)) = 1 := by
      rw [Matrix.discBilin_mk hA₀_sym hA₀_det_ne]
      unfold Matrix.discBilinVal
      have hdot : z₂ ⬝ᵥ A₀.adjugate.mulVec ((2 : ℤ) • Pᵀ.mulVec y) = 4 * A.det * (w ⬝ᵥ y) := by
        have hmove : z₂ ⬝ᵥ A₀.adjugate.mulVec ((2 : ℤ) • Pᵀ.mulVec y) =
            ((2 : ℤ) • z₂) ⬝ᵥ A₀.adjugate.mulVec (Pᵀ.mulVec y) := by
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
        rw [hmove, hz₂_two, hdot_PT, hdot_A_adj]
        ring
      rw [hdot, hA₀_det]
      have hAC : (A.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hA_det_ne
      have harg : 2 * (Real.pi : ℂ) * Complex.I *
          ((4 * A.det * (w ⬝ᵥ y) : ℤ) : ℂ) / ((4 * A.det : ℤ) : ℂ) =
          (((w ⬝ᵥ y : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [Int.cast_mul, Int.cast_ofNat]
        field_simp [hAC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    fin_cases a
    · change Matrix.discBilin A₀ 0 _ = 1
      rw [Matrix.discBilin_comm hA₀_sym hA₀_det_ne,
        Matrix.discBilin_zero_right hA₀_sym hA₀_det_ne]
    · exact hbil1
    · exact hbil2
    · change Matrix.discBilin A₀ q₃ _ = 1
      have hq3_eq : q₃ = q₁ + q₂ :=
        (Submodule.Quotient.mk_add (Matrix.discSubmodule A₀)).symm
      rw [hq3_eq, Matrix.discBilin_comm hA₀_sym hA₀_det_ne,
        Matrix.discBilin_add_right hA₀_sym hA₀_det_ne,
        Matrix.discBilin_comm hA₀_sym hA₀_det_ne _ q₁,
        Matrix.discBilin_comm hA₀_sym hA₀_det_ne _ q₂, hbil1, hbil2, mul_one]
  -- Step 5: Bijection `Φ : Fin 4 × discGroup A ≃ discGroup A₀`.
  let Φ : Fin 4 × Matrix.DiscriminantGroup A → Matrix.DiscriminantGroup A₀ :=
    fun p => q p.1 + j₇ p.2
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨a, y⟩ ⟨b, y'⟩ hab
    dsimp only [Φ] at hab
    have hdiff : q a - q b = j₇ (y' - y) := by
      rw [map_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (j₇ y')]; exact hab)
    have h2d : (2 : ℤ) • (q a - q b) = 0 := by rw [smul_sub, h2q a, h2q b, sub_zero]
    have h7d : (7 : ℤ) • (q a - q b) = 0 := by
      rw [hdiff, ← map_zsmul, h7_discA (y' - y), map_zero]
    have hd0 : q a - q b = 0 := by
      have hcomb : q a - q b = (7 : ℤ) • (q a - q b) - (3 : ℤ) • ((2 : ℤ) • (q a - q b)) := by
        rw [smul_smul]; norm_num; module
      rw [hcomb, h7d, h2d, smul_zero, sub_zero]
    have ha_eq : a = b := hq_inj (sub_eq_zero.mp hd0)
    have hy_eq : y = y' := by
      rw [hd0] at hdiff
      exact (sub_eq_zero.mp (hj7_inj (by rw [map_zero]; exact hdiff.symm))).symm
    exact Prod.ext ha_eq hy_eq
  have hΦ_card : Fintype.card (Fin 4 × Matrix.DiscriminantGroup A) =
      Fintype.card (Matrix.DiscriminantGroup A₀) := by
    rw [Fintype.card_prod, Fintype.card_fin, Matrix.card_discriminantGroup A hA_det_ne,
      Matrix.card_discriminantGroup A₀ hA₀_det_ne, hA₀_det, Int.natAbs_mul]
    rfl
  let eΦ : Fin 4 × Matrix.DiscriminantGroup A ≃ Matrix.DiscriminantGroup A₀ :=
    Equiv.ofBijective Φ ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hΦ_card⟩)
  -- Step 6: Factor `∑_{discGroup A₀} discChar A₀` into `(2 * I) * ∑_{discGroup A} discChar A₀ (j₇ y)`.
  have hsum_factor :
      ∑ x : Matrix.DiscriminantGroup A₀, Matrix.discChar A₀ x =
        (2 * Complex.I) * ∑ y : Matrix.DiscriminantGroup A, Matrix.discChar A₀ (j₇ y) := by
    rw [← Fintype.sum_equiv eΦ _ _ (fun _ => rfl)]
    simp only [eΦ, Equiv.ofBijective_apply, Φ]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (a : Fin 4) (y : Matrix.DiscriminantGroup A),
        Matrix.discChar A₀ (q a + j₇ y) =
          Matrix.discChar A₀ (q a) * Matrix.discChar A₀ (j₇ y) := fun a y => by
      rw [Matrix.discChar_add hA₀_sym hA₀_even hA₀_det_ne, horth a y, mul_one]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    have hsum4 : ∑ a : Fin 4, Matrix.discChar A₀ (q a) = 2 * Complex.I := by
      rw [Fin.sum_univ_four]
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hval0, hval1, hval2, hval3]
      ring
    rw [hsum4]
  -- Step 7: Evaluate the 7-part sum using `ConwayLattice.R13QuadSumF7.quad_gauss7_two`.
  have h7adj : (7 : ℤ) • A.adjugate = A.det • B := by
    calc
      (7 : ℤ) • A.adjugate = A.adjugate * ((7 : ℤ) • 1) := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = A.adjugate * (A * B) := by rw [sys.hAB]
      _ = (A.adjugate * A) * B := (Matrix.mul_assoc _ _ _).symm
      _ = A.det • B := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hchar_j7 : ∀ y : Fin 22 → ℤ,
      Matrix.discChar A₀ (j₇ (Submodule.Quotient.mk y)) =
        ConwayLattice.R13Oddity.e7 zeta7 (2 * ((fun i => (y i : ZMod 7)) ⬝ᵥ (B7 sys).mulVec (fun i => (y i : ZMod 7)))) := by
    intro y
    change Matrix.discChar A₀ (Submodule.Quotient.mk ((2 : ℤ) • Pᵀ.mulVec y)) = _
    rw [Matrix.discChar_mk hA₀_sym hA₀_even hA₀_det_ne]
    unfold Matrix.discQuadVal
    have hq7 : 7 * (((2 : ℤ) • Pᵀ.mulVec y) ⬝ᵥ A₀.adjugate.mulVec ((2 : ℤ) • Pᵀ.mulVec y)) =
        16 * A.det * (y ⬝ᵥ B.mulVec y) := by
      calc
        7 * (((2 : ℤ) • Pᵀ.mulVec y) ⬝ᵥ A₀.adjugate.mulVec ((2 : ℤ) • Pᵀ.mulVec y))
            = 7 * (4 * (Pᵀ.mulVec y ⬝ᵥ A₀.adjugate.mulVec (Pᵀ.mulVec y))) := by
              rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
              ring
        _ = 16 * (y ⬝ᵥ ((7 : ℤ) • A.adjugate).mulVec y) := by
              rw [hdot_PT, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
        _ = 16 * A.det * (y ⬝ᵥ B.mulVec y) := by
              rw [h7adj, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
    rw [hA₀_det]
    have hAC : (A.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hA_det_ne
    have hq7C : (7 : ℂ) * ((((2 : ℤ) • Pᵀ.mulVec y) ⬝ᵥ A₀.adjugate.mulVec ((2 : ℤ) • Pᵀ.mulVec y) : ℤ) : ℂ) =
        16 * (A.det : ℂ) * ((y ⬝ᵥ B.mulVec y : ℤ) : ℂ) := by exact_mod_cast hq7
    have harg : (Real.pi : ℂ) * Complex.I *
        ((((2 : ℤ) • Pᵀ.mulVec y) ⬝ᵥ A₀.adjugate.mulVec ((2 : ℤ) • Pᵀ.mulVec y) : ℤ) : ℂ) /
        ((4 * A.det : ℤ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((2 * (y ⬝ᵥ B.mulVec y) : ℤ) : ℂ) / 7 := by
      have h7ne : (7 : ℂ) ≠ 0 := by norm_num
      have h4Ane : ((4 * A.det : ℤ) : ℂ) ≠ 0 := by
        rw [Int.cast_mul, Int.cast_ofNat]
        exact mul_ne_zero (by norm_num) hAC
      rw [div_eq_div_iff h4Ane h7ne]
      simp only [Int.cast_mul, Int.cast_ofNat]
      linear_combination (Real.pi : ℂ) * Complex.I * hq7C
    rw [harg, exp_two_pi_I_div7_eq_e7]
    refine congrArg (ConwayLattice.R13Oddity.e7 zeta7) ?_
    simp only [Int.cast_mul, Int.cast_ofNat, dotProduct, Matrix.mulVec, Int.cast_sum, B7,
      Matrix.map_apply]
    rfl
  -- Evaluate the 7-part sum over `discGroup A` (handling `sys.k = 0` separately from `sys.k > 0`).
  have hsum7 :
      ∑ y : Matrix.DiscriminantGroup A, Matrix.discChar A₀ (j₇ y) =
        (ConwayLattice.R13Oddity.chi7 (discGramMat sys u).det : ℂ) * ConwayLattice.R13Oddity.gauss7 zeta7 ^ sys.k := by
    by_cases hk0 : sys.k = 0
    · have hcard1 : Fintype.card (Matrix.DiscriminantGroup A) = 1 := by
        rw [Matrix.card_discriminantGroup A hA_det_ne, hA_det, hk0]
        rfl
      have _ : Subsingleton (Matrix.DiscriminantGroup A) :=
        Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      have hL : ∑ y : Matrix.DiscriminantGroup A, Matrix.discChar A₀ (j₇ y) = 1 := by
        rw [Fintype.sum_subsingleton _ 0, map_zero,
          Matrix.discChar_zero hA₀_sym hA₀_even hA₀_det_ne]
      have hdet1 : (discGramMat sys u).det = 1 := by
        have : IsEmpty (Fin sys.k) := by rw [hk0]; infer_instance
        exact Matrix.det_isEmpty
      rw [hL, hdet1, ConwayLattice.R13Oddity.chi7_one, hk0, pow_zero, Int.cast_one, mul_one]
    have : Nonempty (Fin sys.k) := ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
    let K := LinearMap.range (Matrix.mulVecLin (A7 sys))
    let bV : Module.Basis (Fin sys.k) (ZMod 7) (DiscSpace sys) :=
      basisOfLinearIndependentOfCardEqFinrank hu (by rw [Fintype.card_fin, finrank_discSpace sys])
    let eQ := discGroupEquivCokerMod7 A B sys.hAB
    let eK : (Fin sys.k → ZMod 7) ≃ Matrix.DiscriminantGroup A :=
      bV.equivFun.symm.toEquiv.trans eQ.symm.toEquiv
    let uInt : Fin sys.k → (Fin 22 → ℤ) := fun i j => (u i j).val
    have heK_apply : ∀ c : Fin sys.k → ZMod 7,
        eK c = Submodule.Quotient.mk (p := Matrix.discSubmodule A)
          (∑ i : Fin sys.k, ((c i).val : ℤ) • uInt i) := by
      intro c
      apply eQ.injective
      have hL : eQ (eK c) = bV.equivFun.symm c := by
        change eQ (eQ.symm (bV.equivFun.symm c)) = _
        exact eQ.apply_symm_apply _
      rw [hL]
      have hR : eQ (Submodule.Quotient.mk (∑ i : Fin sys.k, ((c i).val : ℤ) • uInt i)) =
          Submodule.Quotient.mk (p := K)
            (fun j => ((∑ i : Fin sys.k, ((c i).val : ℤ) • uInt i) j : ZMod 7)) := rfl
      rw [hR]
      have hsum_bV : bV.equivFun.symm c =
          Submodule.Quotient.mk (p := K) (∑ i : Fin sys.k, c i • u i) := by
        rw [Module.Basis.equivFun_symm_apply]
        change _ = K.mkQ (∑ i : Fin sys.k, c i • u i)
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        simp [bV, coe_basisOfLinearIndependentOfCardEqFinrank]
      rw [hsum_bV]
      congr 1
      ext j
      simp only [uInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← Fintype.sum_equiv eK _ _ (fun _ => rfl)]
    have hrew : ∀ c : Fin sys.k → ZMod 7,
        Matrix.discChar A₀ (j₇ (eK c)) =
          ConwayLattice.R13Oddity.e7 zeta7 (2 * (c ⬝ᵥ (discGramMat sys u).mulVec c)) := by
      intro c
      rw [heK_apply c, hchar_j7]
      refine congrArg (ConwayLattice.R13Oddity.e7 zeta7) ?_
      refine congrArg (2 * ·) ?_
      have hvec : (fun j => ((∑ i : Fin sys.k, ((c i).val : ℤ) • uInt i) j : ZMod 7)) =
          ∑ i : Fin sys.k, c i • u i := by
        ext j
        simp only [uInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
          Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hvec]
      calc
        (∑ i : Fin sys.k, c i • u i) ⬝ᵥ (B7 sys).mulVec (∑ j : Fin sys.k, c j • u j)
            = ∑ i : Fin sys.k, c i * (u i ⬝ᵥ ∑ j : Fin sys.k, c j • (B7 sys).mulVec (u j)) := by
              simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, smul_dotProduct,
                smul_eq_mul]
        _ = ∑ i : Fin sys.k, c i * ∑ j : Fin sys.k, (discGramMat sys u) i j * c j := by
              refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
              simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, discGramMat, Matrix.of_apply]
              refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        _ = c ⬝ᵥ (discGramMat sys u).mulVec c := rfl
    simp_rw [hrew]
    obtain ⟨hQ_symm, hQ_det⟩ := discGramMat_isSymm_and_det_ne_zero sys u hu
    exact ConwayLattice.R13QuadSumF7.quad_gauss7_two root7_zeta7 (discGramMat sys u) hQ_symm hQ_det
  -- Step 8: Equate with `Matrix.milgram_even_posdef A₀` and apply `R13Oddity.phase_of_milgram`.
  have hMilgram := Matrix.milgram_even_posdef A₀ hA₀_sym hA₀_even hA₀_pos
  rw [finsum_eq_sum_of_fintype] at hMilgram
  rw [hsum_factor, hsum7, hA₀_det, hA_det] at hMilgram
  have hsqrt_rhs : (Real.sqrt (((4 : ℤ) * (7 : ℤ) ^ sys.k : ℤ) : ℝ) : ℂ) =
      2 * (Real.sqrt 7 : ℂ) ^ sys.k := by
    have hsqrt_pow7 : Real.sqrt ((7 : ℝ) ^ sys.k) = (Real.sqrt 7) ^ sys.k := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      hsqrt_pow7]
    push_cast
    rfl
  rw [hsqrt_rhs, exp_22_pi_I_div4] at hMilgram
  have hg_sq : (ConwayLattice.R13Oddity.gauss7 zeta7) ^ 2 = -7 :=
    ConwayLattice.R13Oddity.gauss7_sq root7_zeta7
  have hs_sq : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    norm_num
  have hs_ne : (Real.sqrt 7 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨_, hQ_det⟩ := discGramMat_isSymm_and_det_ne_zero sys u hu
  have hchi_pm : ConwayLattice.R13Oddity.chi7 (discGramMat sys u).det = 1 ∨
      ConwayLattice.R13Oddity.chi7 (discGramMat sys u).det = -1 := by
    unfold ConwayLattice.R13Oddity.chi7
    rw [if_neg hQ_det]
    split_ifs <;> simp
  have hchi_pmC : (ConwayLattice.R13Oddity.chi7 (discGramMat sys u).det : ℂ) = 1 ∨
      (ConwayLattice.R13Oddity.chi7 (discGramMat sys u).det : ℂ) = -1 := by
    rcases hchi_pm with h1 | h1 <;> [left; right] <;> simp [h1]
  have hphase := ConwayLattice.R13Oddity.phase_of_milgram Complex.I (ConwayLattice.R13Oddity.gauss7 zeta7) (Real.sqrt 7 : ℂ)
    (ConwayLattice.R13Oddity.chi7 (discGramMat sys u).det : ℂ) Complex.I_sq hg_sq hs_sq hs_ne two_ne_zero
    hchi_pmC sys.k hMilgram
  refine ⟨hphase.1, ?_⟩
  have hC : ((ConwayLattice.R13Oddity.chi7 (discGramMat sys u).det : ℤ) : ℂ) =
      (((-1 : ℤ) ^ (sys.k / 2 + 1) : ℤ) : ℂ) := by
    simpa using hphase.2
  exact Int.cast_injective hC

end MilgramApplication

/-! ## Section 5. Headline Unconditional M8 Theorems on `QuotientSystem` -/

section HeadlineM8

/-- Canonical lift of a `ZMod 7`-basis of `DiscSpace sys`. -/
noncomputable def canonicalDiscLift {S : Fin 42 → Fin 42 → ℤ} (sys : Rank22System S) :
    Fin sys.k → (Fin 22 → ZMod 7) :=
  let bV : Module.Basis (Fin sys.k) (ZMod 7) (DiscSpace sys) :=
    (Module.finBasis (ZMod 7) (DiscSpace sys)).reindex (finCongr (finrank_discSpace sys))
  fun i => Quotient.out (bV i)

lemma canonicalDiscLift_linearIndependent {S : Fin 42 → Fin 42 → ℤ} (sys : Rank22System S) :
    LinearIndependent (ZMod 7)
      (fun i : Fin sys.k => Submodule.Quotient.mk
        (p := LinearMap.range (Matrix.mulVecLin (A7 sys))) (canonicalDiscLift sys i)) := by
  let bV : Module.Basis (Fin sys.k) (ZMod 7) (DiscSpace sys) :=
    (Module.finBasis (ZMod 7) (DiscSpace sys)).reindex (finCongr (finrank_discSpace sys))
  have heq : (fun i : Fin sys.k => Submodule.Quotient.mk
      (p := LinearMap.range (Matrix.mulVecLin (A7 sys))) (canonicalDiscLift sys i)) = bV := by
    funext i
    exact Quotient.out_eq (bV i)
  rw [heq]
  exact bV.linearIndependent

/-- **M8 Full Theorem (`R13` + discriminant Legendre symbol at `r = 13`) on any `Rank22System S`:**
1. `rankMod7 (MsSMat S)` is odd;
2. `rankMod7 (MsSMat S) ≤ 13`;
3. If `rankMod7 (MsSMat S) = 13`, then for EVERY basis lift `u` of `DiscSpace sys`, the `k × k`
   (`2 × 2`) discriminant Gram matrix `Q' = discGramMat sys u` is symmetric, nonsingular, and
   satisfies `chi7 Q'.det = 1`. -/
theorem r13_of_rank22System {S : Fin 42 → Fin 42 → ℤ} (sys : Rank22System S)
    (u : Fin sys.k → (Fin 22 → ZMod 7))
    (hu : LinearIndependent (ZMod 7)
      (fun i : Fin sys.k => Submodule.Quotient.mk (p := LinearMap.range (Matrix.mulVecLin (A7 sys))) (u i))) :
    Odd (rankMod7 (MsSMat S)) ∧
    rankMod7 (MsSMat S) ≤ 13 ∧
    (rankMod7 (MsSMat S) = 13 → ConwayLattice.R13Oddity.chi7 (discGramMat sys u).det = 1) := by
  have hphase := milgram_phase_of_rank22System sys u hu
  have hk_le15 : sys.k ≤ 15 := by have := sys.hk_eq; omega
  have hk0 : sys.k = 0 → ConwayLattice.R13Oddity.chi7 (discGramMat sys u).det = 1 := by
    intro hk0
    have hdet1 : (discGramMat sys u).det = 1 := by
      have : IsEmpty (Fin sys.k) := by rw [hk0]; infer_instance
      exact Matrix.det_isEmpty
    rw [hdet1]
    exact ConwayLattice.R13Oddity.chi7_one
  have hr13 := ConwayLattice.R13Oddity.r13_of_phase (R := ℤ) (by decide : (2 : ℤ) ≠ 0)
    (ConwayLattice.R13Oddity.chi7 (discGramMat sys u).det) sys.k hk_le15 hphase hk0
  have hr_eq : 15 - sys.k = rankMod7 (MsSMat S) := by
    have h1 := sys.hk_eq
    have h2 := sys.hr_le
    omega
  rw [hr_eq] at hr13
  exact ⟨Nat.odd_iff.mpr hr13.1, hr13.2.1, hr13.2.2⟩

/-- **M8 Headline Theorem 1 (`R13` unconditionally on `Matrix99.Z2Quotient.QuotientSystem`):**
For every `(Q, S)` satisfying `QuotientSystem Q S`, `rank_{F₇}(M_sS)` is odd and `≤ 13`. -/
theorem r13_of_quotientSystem {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) :
    Odd (rankMod7 (MsSMat S)) ∧ rankMod7 (MsSMat S) ≤ 13 := by
  let sys := mkRank22System h
  have hres := r13_of_rank22System sys (canonicalDiscLift sys) (canonicalDiscLift_linearIndependent sys)
  exact ⟨hres.1, hres.2.1⟩

/-- **M8 Headline Theorem 2 (`ε₁ = +1` at `r = 13` unconditionally on `QuotientSystem`):**
For every `(Q, S)` satisfying `QuotientSystem Q S` with `rank_{F₇}(M_sS) = 13`, the `2 × 2`
discriminant form `Q'` on `N*/N ≃ (ZMod 7)²` (with respect to any basis lift `u`) is symmetric,
nonsingular, and has `chi7 Q'.det = 1`. -/
theorem r13_disc_det_qr7 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (hr13 : rankMod7 (MsSMat S) = 13)
    (u : Fin (mkRank22System h).k → (Fin 22 → ZMod 7))
    (hu : LinearIndependent (ZMod 7)
      (fun i => Submodule.Quotient.mk
        (p := LinearMap.range (Matrix.mulVecLin (A7 (mkRank22System h)))) (u i))) :
    (discGramMat (mkRank22System h) u).IsSymm ∧
    (discGramMat (mkRank22System h) u).det ≠ 0 ∧
    ConwayLattice.R13Oddity.chi7 (discGramMat (mkRank22System h) u).det = 1 := by
  let sys := mkRank22System h
  obtain ⟨hsym, hdet⟩ := discGramMat_isSymm_and_det_ne_zero sys u hu
  have hres := r13_of_rank22System sys u hu
  exact ⟨hsym, hdet, hres.2.2 hr13⟩

/-- **M8 Corollary (Principal submatrix rank bound):**
Every principal submatrix `(MsSMat S).submatrix idx idx` has `F₇`-rank `≤ 13`. -/
theorem r13_principal_submatrix_rank_le {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) {m : ℕ} (idx : Fin m → Fin 42) :
    rankMod7 ((MsSMat S).submatrix idx idx) ≤ 13 := by
  let P : Matrix (Fin m) (Fin 42) (ZMod 7) := Matrix.of fun i o => if o = idx i then 1 else 0
  have hsub : ((MsSMat S).submatrix idx idx).map (Int.cast : ℤ → ZMod 7) =
      P * ((MsSMat S).map (Int.cast : ℤ → ZMod 7)) * Pᵀ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      P, Matrix.of_apply]
    rw [Finset.sum_eq_single (idx j)]
    · simp [Finset.sum_ite_eq']
    · intro o _ ho; simp [ho]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hle : rankMod7 ((MsSMat S).submatrix idx idx) ≤ rankMod7 (MsSMat S) := by
    unfold rankMod7
    rw [hsub]
    exact (finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)
  exact hle.trans (r13_of_quotientSystem h).2

/-- **M8 Corollary (`14 × 14` principal minor vanishing mod 7):**
Every `14 × 14` principal submatrix of `M_sS` is singular over `ZMod 7`. -/
theorem r13_minor14_det_zero {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (idx : Fin 14 → Fin 42) :
    (((MsSMat S).submatrix idx idx).map (Int.cast : ℤ → ZMod 7)).det = 0 := by
  by_contra hdet
  let M14 : Matrix (Fin 14) (Fin 14) (ZMod 7) :=
    ((MsSMat S).submatrix idx idx).map (Int.cast : ℤ → ZMod 7)
  have hunit : IsUnit M14.det := isUnit_iff_ne_zero.mpr hdet
  have hsurj : LinearMap.range (Matrix.mulVecLin M14) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨M14⁻¹.mulVec y, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M14 hunit,
      Matrix.one_mulVec]
  have hrank14 : rankMod7 ((MsSMat S).submatrix idx idx) = 14 := by
    unfold rankMod7
    change Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin M14)) = 14
    rw [hsurj, finrank_top, Module.finrank_fin_fun]
  have hle := r13_principal_submatrix_rank_le h idx
  omega

end HeadlineM8

end R13Bridge
end ConwayLattice

#print axioms ConwayLattice.R13Bridge.V4Mat_mul_Mp_mul_transpose
#print axioms ConwayLattice.R13Bridge.rankMod7_Mp_sys
#print axioms ConwayLattice.R13Bridge.trace_Mp_sys
#print axioms ConwayLattice.R13Bridge.exists_rank22System
#print axioms ConwayLattice.R13Bridge.range_A7_eq_ker_B7
#print axioms ConwayLattice.R13Bridge.discGramMat_isSymm_and_det_ne_zero
#print axioms ConwayLattice.R13Bridge.chi7_discGramMat_eq
#print axioms ConwayLattice.R13Bridge.milgram_phase_of_rank22System
#print axioms ConwayLattice.R13Bridge.r13_of_rank22System
#print axioms ConwayLattice.R13Bridge.r13_of_quotientSystem
#print axioms ConwayLattice.R13Bridge.r13_disc_det_qr7
#print axioms ConwayLattice.R13Bridge.r13_principal_submatrix_rank_le
#print axioms ConwayLattice.R13Bridge.r13_minor14_det_zero
