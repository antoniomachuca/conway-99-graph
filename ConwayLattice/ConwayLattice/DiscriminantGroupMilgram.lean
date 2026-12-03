/-
Copyright (c) 2026 Antonio Machuca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Machuca
-/
module

public import ConwayLattice.QuadraticGaussSumSign
public import ConwayLattice.EvenOrthSublattice
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic.Ring

/-!
# Discriminant Group and Milgram's Formula for Even Positive-Definite Lattices

This file develops the discriminant group `D(A) = ℤⁿ / A ℤⁿ` of a nonsingular even symmetric
integer Gram matrix `A`, its quadratic and bilinear characters, overlattice Gauss-sum invariance,
and Milgram's Gauss-sum formula for even positive-definite integer lattices.

## Main definitions

* `Matrix.discSubmodule A`: the column lattice `A ℤⁿ` as a `ℤ`-submodule of `Fin n → ℤ`.
* `Matrix.DiscriminantGroup A`: the discriminant group `(Fin n → ℤ) ⧸ discSubmodule A` in dual
  coordinates.
* `Matrix.discChar A`: the discriminant quadratic character
  `[x] ↦ Complex.exp (π * I * (x ⬝ᵥ A.adjugate.mulVec x) / A.det)`.
* `Matrix.discBilin A`: the discriminant bilinear character
  `([x], [y]) ↦ Complex.exp (2 * π * I * (x ⬝ᵥ A.adjugate.mulVec y) / A.det)`.

## Main results

* `Matrix.natCard_discriminantGroup` and `Matrix.finite_discriminantGroup`: for `A.det ≠ 0`,
  `DiscriminantGroup A` is finite of cardinality `A.det.natAbs`.
* `Matrix.discChar_add`: polarization `discChar A (x + y) = discChar A x * discChar A y *
  discBilin A x y`.
* `Matrix.milgram_diagonal`: Milgram's formula for positive-definite even diagonal lattices.
* `Matrix.overlattice_gauss_sum`: for any even symmetric nonsingular `A` and nonsingular `P`,
  `∑ᶠ x : DiscriminantGroup (Pᵀ * A * P), discChar (Pᵀ * A * P) x =
    |det P| * ∑ᶠ y : DiscriminantGroup A, discChar A y`.
* `Matrix.milgram_even_posDef` and `Matrix.milgram_even_posdef`: Milgram's formula for every
  even positive-definite integer lattice.

## References

* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Appendix 4.
* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*,
  Math. USSR Izv. 14 (1980), 103–167.
-/

@[expose] public section

open Complex Real Finset Matrix
open scoped Real

namespace Matrix

/-! ### Discriminant group and basic linear-algebra lemmas -/

/-- The column lattice `A ℤⁿ` as a `ℤ`-submodule of `Fin n → ℤ`. -/
abbrev discSubmodule {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) :=
  LinearMap.range (Matrix.mulVecLin A)

/-- The discriminant group `D(A) = ℤⁿ / A ℤⁿ` of an integer Gram matrix `A` in dual coordinates. -/
abbrev DiscriminantGroup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Type :=
  (Fin n → ℤ) ⧸ discSubmodule A

/-- Left cancellation of matrix multiplication for a nonsingular integer matrix. -/
lemma mul_left_cancel_of_det_ne_zero {n : ℕ} {M X Y : Matrix (Fin n) (Fin n) ℤ}
    (hdet : M.det ≠ 0) (h : M * X = M * Y) : X = Y := by
  have h1 : M.adjugate * (M * X) = M.adjugate * (M * Y) := congrArg (M.adjugate * ·) h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.one_mul] at h1
  ext i j
  have hij := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hdet hij

/-- Right cancellation of matrix multiplication for a nonsingular integer matrix. -/
lemma mul_right_cancel_of_det_ne_zero {n : ℕ} {M X Y : Matrix (Fin n) (Fin n) ℤ}
    (hdet : M.det ≠ 0) (h : X * M = Y * M) : X = Y := by
  have h1 : (X * M) * M.adjugate = (Y * M) * M.adjugate := congrArg (· * M.adjugate) h
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_one] at h1
  ext i j
  have hij := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hdet hij

/-- For any nonsingular integer matrix `A`, `Nat.card (DiscriminantGroup A) = A.det.natAbs`. -/
theorem natCard_discriminantGroup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hdet : A.det ≠ 0) :
    Nat.card (DiscriminantGroup A) = A.det.natAbs := by
  have hinj : Function.Injective (Matrix.mulVecLin A) := mulVec_injective_of_det_ne_zero hdet
  let e : (Fin n → ℤ) ≃ₗ[ℤ] discSubmodule A := LinearEquiv.ofInjective (Matrix.mulVecLin A) hinj
  have h := Submodule.natAbs_det_equiv (discSubmodule A) e.toAddEquiv
  have hcomp :
      (discSubmodule A).subtype ∘ₗ
        AddMonoidHom.toIntLinearMap (e.toAddEquiv : (Fin n → ℤ) →+ discSubmodule A) =
      Matrix.toLin' A := by
    ext v i; rfl
  rw [hcomp, LinearMap.det_toLin'] at h
  exact h.symm

/-- For any nonsingular integer matrix `A`, `DiscriminantGroup A` is finite. -/
theorem finite_discriminantGroup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hdet : A.det ≠ 0) :
    Finite (DiscriminantGroup A) := by
  have hcard : Nat.card (DiscriminantGroup A) ≠ 0 := by
    rw [natCard_discriminantGroup A hdet]
    exact Int.natAbs_ne_zero.mpr hdet
  exact Nat.finite_of_card_ne_zero hcard

/-- Cardinality of `DiscriminantGroup A` equals `A.det.natAbs` for any `Fintype` instance. -/
theorem card_discriminantGroup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    [Fintype (DiscriminantGroup A)] (hdet : A.det ≠ 0) :
    Fintype.card (DiscriminantGroup A) = A.det.natAbs := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_discriminantGroup A hdet

/-! ### Quadratic and bilinear discriminant characters -/

/-- Quadratic character pre-value `exp (π * I * xᵀ A⁻¹ x)` in dual coordinates via `A.adjugate`. -/
noncomputable def discQuadVal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I *
    ((x ⬝ᵥ A.adjugate.mulVec x : ℤ) : ℂ) / (A.det : ℂ))

/-- Bilinear character pre-value `exp (2 * π * I * xᵀ A⁻¹ y)` via `A.adjugate`. -/
noncomputable def discBilinVal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((x ⬝ᵥ A.adjugate.mulVec y : ℤ) : ℂ) / (A.det : ℂ))

/-- The discriminant quadratic character `q_A : DiscriminantGroup A → ℂ`. -/
noncomputable def discChar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (x : DiscriminantGroup A) : ℂ :=
  discQuadVal A (Quotient.out x)

/-- The discriminant bilinear character `b_A : DiscriminantGroup A → DiscriminantGroup A → ℂ`. -/
noncomputable def discBilin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (x y : DiscriminantGroup A) : ℂ :=
  discBilinVal A (Quotient.out x) (Quotient.out y)

private lemma dotProduct_adjugate_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hsym : A.IsSymm) (x y : Fin n → ℤ) :
    x ⬝ᵥ A.adjugate.mulVec y = y ⬝ᵥ A.adjugate.mulVec x := by
  have hadj_sym : A.adjugate.IsSymm := by
    rw [Matrix.IsSymm, Matrix.adjugate_transpose, hsym.eq]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hadj_sym.eq]

/-- Translation invariance of `discQuadVal A` under `A ℤⁿ` when `A` is even, symmetric, and
nonsingular. -/
theorem discQuadVal_add_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hsym : A.IsSymm) (heven : ∀ i, Even (A i i)) (hdet : A.det ≠ 0) (x u : Fin n → ℤ) :
    discQuadVal A (x + A.mulVec u) = discQuadVal A x := by
  have hquad :
      (x + A.mulVec u) ⬝ᵥ A.adjugate.mulVec (x + A.mulVec u) =
        x ⬝ᵥ A.adjugate.mulVec x + A.det * (2 * (x ⬝ᵥ u) + u ⬝ᵥ A.mulVec u) := by
    have h1 : A.adjugate.mulVec (A.mulVec u) = A.det • u := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : x ⬝ᵥ A.adjugate.mulVec (A.mulVec u) = A.det * (x ⬝ᵥ u) := by
      rw [h1, dotProduct_smul, smul_eq_mul]
    have h3 : A.mulVec u ⬝ᵥ A.adjugate.mulVec x = A.det * (x ⬝ᵥ u) := by
      rw [dotProduct_adjugate_symm hsym, h2]
    have h4 : A.mulVec u ⬝ᵥ A.adjugate.mulVec (A.mulVec u) = A.det * (u ⬝ᵥ A.mulVec u) := by
      rw [h1, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h2, h3, h4]
    ring
  obtain ⟨k, hk⟩ := quad_even_of_symm_diag_even A hsym heven u
  have hdetC : (A.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  unfold discQuadVal
  rw [hquad, hk]
  have hperiod : Complex.exp ((((x ⬝ᵥ u) + k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I _
  rw [← mul_one (Complex.exp ((Real.pi : ℂ) * Complex.I *
    ((x ⬝ᵥ A.adjugate.mulVec x : ℤ) : ℂ) / (A.det : ℂ))), ← hperiod, ← Complex.exp_add]
  congr 1
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  field_simp [hdetC]
  ring

/-- Translation invariance of `discBilinVal A` in the first argument. -/
theorem discBilinVal_add_mulVec_left {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hsym : A.IsSymm) (hdet : A.det ≠ 0) (x u y : Fin n → ℤ) :
    discBilinVal A (x + A.mulVec u) y = discBilinVal A x y := by
  have h1 : A.mulVec u ⬝ᵥ A.adjugate.mulVec y = A.det * (u ⬝ᵥ y) := by
    rw [dotProduct_adjugate_symm hsym, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hdetC : (A.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  unfold discBilinVal
  rw [add_dotProduct, h1]
  have hperiod : Complex.exp (((u ⬝ᵥ y : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I _
  rw [← mul_one (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((x ⬝ᵥ A.adjugate.mulVec y : ℤ) : ℂ) / (A.det : ℂ))), ← hperiod, ← Complex.exp_add]
  congr 1
  simp only [Int.cast_add, Int.cast_mul]
  field_simp [hdetC]

/-- Symmetry of `discBilinVal A`. -/
theorem discBilinVal_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hsym : A.IsSymm) (x y : Fin n → ℤ) :
    discBilinVal A x y = discBilinVal A y x := by
  unfold discBilinVal
  rw [dotProduct_adjugate_symm hsym]

/-- Translation invariance of `discBilinVal A` in the second argument. -/
theorem discBilinVal_add_mulVec_right {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hsym : A.IsSymm) (hdet : A.det ≠ 0) (x y u : Fin n → ℤ) :
    discBilinVal A x (y + A.mulVec u) = discBilinVal A x y := by
  rw [discBilinVal_comm hsym, discBilinVal_add_mulVec_left hsym hdet, discBilinVal_comm hsym]

/-- Well-definedness of `discChar A` on cosets of `discSubmodule A`. -/
theorem discChar_mk {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hsym : A.IsSymm) (heven : ∀ i, Even (A i i)) (hdet : A.det ≠ 0) (x : Fin n → ℤ) :
    discChar A (Submodule.Quotient.mk x) = discQuadVal A x := by
  unfold discChar
  have hrel : Quotient.out (Submodule.Quotient.mk (p := discSubmodule A) x) - x ∈
      discSubmodule A :=
    (Submodule.Quotient.eq (discSubmodule A)).mp (Quotient.out_eq _)
  obtain ⟨u, hu⟩ := hrel
  have hout : Quotient.out (Submodule.Quotient.mk (p := discSubmodule A) x) = x + A.mulVec u :=
    eq_add_of_sub_eq' hu.symm
  rw [hout]
  exact discQuadVal_add_mulVec hsym heven hdet x u

/-- Well-definedness of `discBilin A` on cosets of `discSubmodule A`. -/
theorem discBilin_mk {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hsym : A.IsSymm) (hdet : A.det ≠ 0) (x y : Fin n → ℤ) :
    discBilin A (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = discBilinVal A x y := by
  unfold discBilin
  have hx : Quotient.out (Submodule.Quotient.mk (p := discSubmodule A) x) - x ∈
      discSubmodule A :=
    (Submodule.Quotient.eq (discSubmodule A)).mp (Quotient.out_eq _)
  have hy : Quotient.out (Submodule.Quotient.mk (p := discSubmodule A) y) - y ∈
      discSubmodule A :=
    (Submodule.Quotient.eq (discSubmodule A)).mp (Quotient.out_eq _)
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  have houtx : Quotient.out (Submodule.Quotient.mk (p := discSubmodule A) x) = x + A.mulVec u :=
    eq_add_of_sub_eq' hu.symm
  have houty : Quotient.out (Submodule.Quotient.mk (p := discSubmodule A) y) = y + A.mulVec v :=
    eq_add_of_sub_eq' hv.symm
  rw [houtx, houty, discBilinVal_add_mulVec_left hsym hdet, discBilinVal_add_mulVec_right hsym hdet]

/-- `discChar A 0 = 1`. -/
theorem discChar_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hsym : A.IsSymm) (heven : ∀ i, Even (A i i)) (hdet : A.det ≠ 0) :
    discChar A 0 = 1 := by
  change discChar A (Submodule.Quotient.mk 0) = 1
  rw [discChar_mk hsym heven hdet]
  simp [discQuadVal]

/-- Polarization law on `DiscriminantGroup A`:
`discChar A (x + y) = discChar A x * discChar A y * discBilin A x y`. -/
theorem discChar_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hsym : A.IsSymm) (heven : ∀ i, Even (A i i)) (hdet : A.det ≠ 0)
    (x y : DiscriminantGroup A) :
    discChar A (x + y) = discChar A x * discChar A y * discBilin A x y := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  rw [← Submodule.Quotient.mk_add, discChar_mk hsym heven hdet, discChar_mk hsym heven hdet,
    discChar_mk hsym heven hdet, discBilin_mk hsym hdet]
  unfold discQuadVal discBilinVal
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hq : (x + y) ⬝ᵥ A.adjugate.mulVec (x + y) =
      x ⬝ᵥ A.adjugate.mulVec x + y ⬝ᵥ A.adjugate.mulVec y +
        2 * (x ⬝ᵥ A.adjugate.mulVec y) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_adjugate_symm hsym y x]
    ring
  rw [hq]
  push_cast
  ring

/-- `discBilin A` is multiplicative in the second argument. -/
theorem discBilin_add_right {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hsym : A.IsSymm) (hdet : A.det ≠ 0) (x y z : DiscriminantGroup A) :
    discBilin A x (y + z) = discBilin A x y * discBilin A x z := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  induction z using Submodule.Quotient.induction_on with | _ z =>
  rw [← Submodule.Quotient.mk_add, discBilin_mk hsym hdet, discBilin_mk hsym hdet,
    discBilin_mk hsym hdet]
  unfold discBilinVal
  rw [← Complex.exp_add]
  congr 1
  rw [Matrix.mulVec_add, dotProduct_add]
  push_cast
  ring

/-- `discBilin A x 0 = 1`. -/
theorem discBilin_zero_right {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hsym : A.IsSymm) (hdet : A.det ≠ 0) (x : DiscriminantGroup A) :
    discBilin A x 0 = 1 := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  change discBilin A (Submodule.Quotient.mk x) (Submodule.Quotient.mk 0) = 1
  rw [discBilin_mk hsym hdet]
  simp [discBilinVal]

/-- Symmetry of `discBilin A`. -/
theorem discBilin_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hsym : A.IsSymm) (hdet : A.det ≠ 0) (x y : DiscriminantGroup A) :
    discBilin A x y = discBilin A y x := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  rw [discBilin_mk hsym hdet, discBilin_mk hsym hdet, discBilinVal_comm hsym]

/-- Character orthogonality on any subgroup `H ≤ DiscriminantGroup A`. -/
theorem discBilin_sum_subgroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    [Fintype (DiscriminantGroup A)] (hsym : A.IsSymm) (hdet : A.det ≠ 0)
    (H : AddSubgroup (DiscriminantGroup A)) [DecidablePred (· ∈ H)] (x : DiscriminantGroup A)
    [Decidable (∀ h ∈ H, discBilin A x h = 1)] :
    ∑ h ∈ Finset.univ.filter (· ∈ H), discBilin A x h =
      if ∀ h ∈ H, discBilin A x h = 1 then
        ((Finset.univ.filter (· ∈ H)).card : ℂ) else 0 := by
  by_cases horth : ∀ h ∈ H, discBilin A x h = 1
  · rw [if_pos horth]
    calc
      ∑ h ∈ Finset.univ.filter (· ∈ H), discBilin A x h
          = ∑ _h ∈ Finset.univ.filter (· ∈ H), (1 : ℂ) :=
            Finset.sum_congr rfl fun h hh ↦ horth h (Finset.mem_filter.mp hh).2
      _ = ((Finset.univ.filter (· ∈ H)).card : ℂ) := by simp
  · rw [if_neg horth]
    push Not at horth
    obtain ⟨h₀, hh₀, hne⟩ := horth
    set S : Finset (DiscriminantGroup A) := Finset.univ.filter (· ∈ H)
    have hmul : discBilin A x h₀ * ∑ h ∈ S, discBilin A x h = ∑ h ∈ S, discBilin A x h := by
      rw [Finset.mul_sum]
      calc
        ∑ h ∈ S, discBilin A x h₀ * discBilin A x h
            = ∑ h ∈ S, discBilin A x (h₀ + h) :=
              Finset.sum_congr rfl fun h _ ↦ (discBilin_add_right hsym hdet x h₀ h).symm
        _ = ∑ h ∈ S, discBilin A x h := by
            refine Finset.sum_bij (fun h _ ↦ h₀ + h) ?_ ?_ ?_ ?_
            · intro h hh
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
              exact H.add_mem hh₀ hh
            · intro _ _ _ _ heq; exact add_left_cancel heq
            · intro h hh
              refine ⟨h - h₀, ?_, by abel⟩
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
              exact H.sub_mem hh hh₀
            · intro _ _; rfl
    have hsub : (discBilin A x h₀ - 1) * ∑ h ∈ S, discBilin A x h = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-! ### Diagonal discriminant group and diagonal Milgram formula -/

/-- Explicit equivalence between `DiscriminantGroup (diagonal (fun i ↦ 2 * m i))` and
`(i : Fin n) → Fin (2 * m i)` when `∀ i, 0 < m i`. -/
noncomputable def discGroupDiagonalEquiv {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    DiscriminantGroup (Matrix.diagonal (fun i : Fin n ↦ 2 * (m i : ℤ))) ≃
      ((i : Fin n) → Fin (2 * m i)) :=
  let D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun i : Fin n ↦ 2 * (m i : ℤ))
  let toFun : DiscriminantGroup D → ((i : Fin n) → Fin (2 * m i)) := fun q i ↦
    ⟨((Quotient.out q) i % (2 * (m i : ℤ))).toNat, by
      have hpos : (0 : ℤ) < 2 * (m i : ℤ) := by have := hm i; omega
      have hnn : 0 ≤ (Quotient.out q) i % (2 * (m i : ℤ)) := Int.emod_nonneg _ hpos.ne'
      have hlt : (Quotient.out q) i % (2 * (m i : ℤ)) < 2 * (m i : ℤ) :=
        Int.emod_lt_of_pos _ hpos
      omega⟩
  have hmod_out : ∀ (x : Fin n → ℤ) (i : Fin n),
      (Quotient.out (Submodule.Quotient.mk (p := discSubmodule D) x)) i % (2 * (m i : ℤ)) =
        x i % (2 * (m i : ℤ)) := fun x i ↦ by
    have hrel : Quotient.out (Submodule.Quotient.mk (p := discSubmodule D) x) - x ∈
        discSubmodule D :=
      (Submodule.Quotient.eq (discSubmodule D)).mp (Quotient.out_eq _)
    obtain ⟨u, hu⟩ := hrel
    have hi : (Quotient.out (Submodule.Quotient.mk (p := discSubmodule D) x)) i =
        x i + (2 * (m i : ℤ)) * u i := by
      have hiu := congrFun hu i
      simp only [D, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.sub_apply] at hiu
      linarith
    rw [hi, Int.add_mul_emod_self_left]
  { toFun := toFun
    invFun := fun r ↦ Submodule.Quotient.mk (fun i : Fin n ↦ ((r i : ℕ) : ℤ))
    left_inv := fun q ↦ by
      induction q using Submodule.Quotient.induction_on with | _ x =>
      change Submodule.Quotient.mk (p := discSubmodule D) _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq]
      refine ⟨fun i ↦ -(x i / (2 * (m i : ℤ))), ?_⟩
      ext i
      simp only [D, toFun, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.sub_apply]
      rw [hmod_out x i]
      have hpos : (0 : ℤ) < 2 * (m i : ℤ) := by have := hm i; omega
      have hnn : 0 ≤ x i % (2 * (m i : ℤ)) := Int.emod_nonneg _ hpos.ne'
      have hdiv := Int.emod_add_mul_ediv (x i) (2 * (m i : ℤ))
      rw [Int.toNat_of_nonneg hnn]
      linarith
    right_inv := fun r ↦ by
      funext i; ext
      dsimp only [toFun]
      rw [hmod_out (fun i ↦ ((r i : ℕ) : ℤ)) i]
      have hpos : (0 : ℤ) < 2 * (m i : ℤ) := by have := hm i; omega
      have hr0 : (0 : ℤ) ≤ ((r i : ℕ) : ℤ) := Nat.cast_nonneg _
      have hrlt : ((r i : ℕ) : ℤ) < 2 * (m i : ℤ) := by have := (r i).isLt; omega
      rw [Int.emod_eq_of_lt hr0 hrlt, Int.toNat_natCast] }

/-- Compatibility of `discChar` with `discGroupDiagonalEquiv`. -/
theorem discChar_discGroupDiagonalEquiv_symm {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (r : (i : Fin n) → Fin (2 * m i)) :
    discChar (Matrix.diagonal (fun i : Fin n ↦ 2 * (m i : ℤ)))
        ((discGroupDiagonalEquiv m hm).symm r) =
      Complex.exp (∑ i : Fin n,
        (Real.pi : ℂ) * Complex.I * ((r i : ℕ) : ℂ) ^ 2 / (2 * (m i : ℂ))) := by
  set D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun i : Fin n ↦ 2 * (m i : ℤ))
  have hsym : D.IsSymm := Matrix.isSymm_diagonal _
  have heven : ∀ i, Even (D i i) := fun i ↦ by
    simp only [D, Matrix.diagonal_apply_eq]; exact even_two_mul _
  have hdet_pos : 0 < D.det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ ↦ by have := hm i; omega
  have hdet : D.det ≠ 0 := hdet_pos.ne'
  set x : Fin n → ℤ := fun i ↦ ((r i : ℕ) : ℤ)
  dsimp only [discGroupDiagonalEquiv, Equiv.coe_fn_symm_mk]
  rw [discChar_mk hsym heven hdet]
  unfold discQuadVal
  congr 1
  have hadj_entry : ∀ i : Fin n, (2 * (m i : ℤ)) * (D.adjugate.mulVec x) i = D.det * x i := by
    intro i
    have hmul : D.mulVec (D.adjugate.mulVec x) = D.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    simpa only [D, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun hmul i
  have hdetC : (D.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hterm : ∀ i : Fin n,
      (Real.pi : ℂ) * Complex.I * ((x i : ℂ) * ((D.adjugate.mulVec x) i : ℂ)) / (D.det : ℂ) =
        (Real.pi : ℂ) * Complex.I * ((r i : ℕ) : ℂ) ^ 2 / (2 * (m i : ℂ)) := fun i ↦ by
    have hmi_ne : (m i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
    have hiC : (2 * (m i : ℂ)) * ((D.adjugate.mulVec x) i : ℂ) = (D.det : ℂ) * (x i : ℂ) := by
      exact_mod_cast hadj_entry i
    have hxC : (x i : ℂ) = ((r i : ℕ) : ℂ) := Int.cast_natCast (r i : ℕ)
    have hfrac : ((x i : ℂ) * ((D.adjugate.mulVec x) i : ℂ)) / (D.det : ℂ) =
        (x i : ℂ) ^ 2 / (2 * (m i : ℂ)) := by
      rw [div_eq_div_iff hdetC (mul_ne_zero two_ne_zero hmi_ne)]
      linear_combination (x i : ℂ) * hiC
    rw [← hxC, mul_div_assoc ((Real.pi : ℂ) * Complex.I),
      mul_div_assoc ((Real.pi : ℂ) * Complex.I), hfrac]
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Milgram's formula for positive-definite even diagonal lattices. -/
theorem milgram_diagonal {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    ∑ᶠ x : DiscriminantGroup (Matrix.diagonal (fun i : Fin n ↦ 2 * (m i : ℤ))),
        discChar (Matrix.diagonal (fun i : Fin n ↦ 2 * (m i : ℤ))) x =
      (Real.sqrt ((Matrix.diagonal (fun i : Fin n ↦ 2 * (m i : ℤ))).det : ℝ) : ℂ) *
        Complex.exp ((n : ℂ) * Real.pi * Complex.I / 4) := by
  have hdet_ne : (Matrix.diagonal (fun i : Fin n ↦ 2 * (m i : ℤ))).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_pos fun i _ ↦ by have := hm i; omega).ne'
  let _ : Fintype (DiscriminantGroup (Matrix.diagonal (fun i : Fin n ↦ 2 * (m i : ℤ)))) :=
    @Fintype.ofFinite _ (finite_discriminantGroup _ hdet_ne)
  rw [finsum_eq_sum_of_fintype,
    ← Fintype.sum_equiv (discGroupDiagonalEquiv m hm).symm _ _ (fun _ ↦ rfl)]
  simp_rw [discChar_discGroupDiagonalEquiv_symm m hm]
  rw [diag_gauss_sum_factor m]
  have hprod :
      ∏ i : Fin n,
          ∑ r ∈ Finset.range (2 * m i),
            Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 / (2 * (m i : ℂ))) =
        ∏ i : Fin n,
          ((Real.sqrt (2 * (m i : ℝ)) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I / 4)) :=
    Finset.prod_congr rfl fun i _ ↦ gauss_sum_even_rank1_polar (hm i)
  rw [hprod, Finset.prod_mul_distrib]
  have hsqrt :
      (∏ i : Fin n, (Real.sqrt (2 * (m i : ℝ)) : ℂ)) =
        (Real.sqrt ((Matrix.diagonal (fun i : Fin n ↦ 2 * (m i : ℤ))).det : ℝ) : ℂ) := by
    rw [Matrix.det_diagonal, Int.cast_prod, ← Complex.ofReal_prod]
    congr 1
    rw [Real.sqrt_prod Finset.univ (fun i _ ↦ by positivity)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast; rfl
  have hexp :
      (∏ _i : Fin n, Complex.exp ((Real.pi : ℂ) * Complex.I / 4)) =
        Complex.exp ((n : ℂ) * Real.pi * Complex.I / 4) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
    congr 1; ring
  rw [hsqrt, hexp]

/-! ### Overlattice Gauss-sum invariance -/

/-- Finite isotropic-subgroup lemma: if `f (x + h) = f x * c x h` for `h ∈ H` and
`∑_{h ∈ H} c x h = #H` on `P`, `0` off `P`, then `∑ x, f x = ∑ x ∈ univ.filter P, f x`. -/
theorem sum_eq_sum_perp {D : Type*} [AddCommGroup D] [Fintype D]
    {R : Type*} [CommRing R] [IsDomain R]
    (H : Finset D) (f : D → R) (c : D → D → R) (P : D → Prop)
    [DecidablePred P] (hH : (H.card : R) ≠ 0)
    (hshift : ∀ x, ∀ h ∈ H, f (x + h) = f x * c x h)
    (horth : ∀ x, ∑ h ∈ H, c x h = if P x then (H.card : R) else 0) :
    ∑ x, f x = ∑ x ∈ Finset.univ.filter P, f x := by
  apply mul_left_cancel₀ hH
  have key : ∀ h : D, ∑ x, f x = ∑ x, f (x + h) := fun h ↦
    (Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _ ↦ rfl)).symm
  calc (H.card : R) * ∑ x, f x
      = ∑ _h ∈ H, ∑ x, f x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ h ∈ H, ∑ x, f (x + h) := Finset.sum_congr rfl (fun h _ ↦ key h)
    _ = ∑ h ∈ H, ∑ x, f x * c x h :=
        Finset.sum_congr rfl (fun h hh ↦ Finset.sum_congr rfl (fun x _ ↦ hshift x h hh))
    _ = ∑ x, f x * ∑ h ∈ H, c x h := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ = ∑ x, (if P x then (H.card : R) * f x else 0) := by
        refine Finset.sum_congr rfl (fun x _ ↦ ?_)
        rw [horth x]; split_ifs <;> ring
    _ = (H.card : R) * ∑ x ∈ Finset.univ.filter P, f x := by
        rw [← Finset.sum_filter, Finset.mul_sum]

/-- Adjugate congruence identity for `B = Pᵀ * A * P`:
`P * (Pᵀ * A * P).adjugate * Pᵀ = P.det ^ 2 • A.adjugate`. -/
lemma mul_adjugate_mul_transpose_of_congr {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) (hP : P.det ≠ 0) :
    P * (Pᵀ * A * P).adjugate * Pᵀ = (P.det ^ 2) • A.adjugate := by
  set B := Pᵀ * A * P
  have hBdet : B.det = P.det ^ 2 * A.det := by
    simp only [B, Matrix.det_mul, Matrix.det_transpose]; ring
  have hPA_det : (Pᵀ * A).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hP hA
  apply mul_left_cancel_of_det_ne_zero hPA_det
  calc
    (Pᵀ * A) * (P * B.adjugate * Pᵀ)
        = (B * B.adjugate) * Pᵀ := by simp only [B, Matrix.mul_assoc]
    _ = (B.det • (1 : Matrix (Fin n) (Fin n) ℤ)) * Pᵀ := by rw [Matrix.mul_adjugate]
    _ = B.det • Pᵀ := by rw [Matrix.smul_mul, Matrix.one_mul]
    _ = (P.det ^ 2 * A.det) • Pᵀ := by rw [hBdet]
    _ = P.det ^ 2 • (Pᵀ * (A.det • (1 : Matrix (Fin n) (Fin n) ℤ))) := by
        rw [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    _ = P.det ^ 2 • (Pᵀ * (A * A.adjugate)) := by rw [Matrix.mul_adjugate]
    _ = (Pᵀ * A) * ((P.det ^ 2) • A.adjugate) := by rw [Matrix.mul_smul, Matrix.mul_assoc]

/-- Adjugate cancellation identity for `B = Pᵀ * A * P`:
`(Pᵀ * A * P).adjugate * (Pᵀ * A) = (P.det * A.det) • P.adjugate`. -/
lemma adjugate_mul_transpose_mul_of_congr {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (hP : P.det ≠ 0) :
    (Pᵀ * A * P).adjugate * (Pᵀ * A) = (P.det * A.det) • P.adjugate := by
  set B := Pᵀ * A * P
  have hBdet : B.det = P.det ^ 2 * A.det := by
    simp only [B, Matrix.det_mul, Matrix.det_transpose]; ring
  apply mul_right_cancel_of_det_ne_zero hP
  calc
    (B.adjugate * (Pᵀ * A)) * P
        = B.adjugate * B := by simp only [B, Matrix.mul_assoc]
    _ = B.det • (1 : Matrix (Fin n) (Fin n) ℤ) := Matrix.adjugate_mul B
    _ = (P.det ^ 2 * A.det) • (1 : Matrix (Fin n) (Fin n) ℤ) := by rw [hBdet]
    _ = (P.det * A.det) • (P.det • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
        rw [smul_smul]; ring_nf
    _ = (P.det * A.det) • (P.adjugate * P) := by rw [Matrix.adjugate_mul]
    _ = ((P.det * A.det) • P.adjugate) * P := by rw [Matrix.smul_mul]

/-- Value of `discQuadVal (Pᵀ * A * P)` on vectors of the form `Pᵀ.mulVec u`. -/
lemma discQuadVal_congr_transpose_mulVec {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) (hP : P.det ≠ 0) (u : Fin n → ℤ) :
    discQuadVal (Pᵀ * A * P) (Pᵀ.mulVec u) = discQuadVal A u := by
  set B := Pᵀ * A * P
  have hBdet : B.det = P.det ^ 2 * A.det := by
    simp only [B, Matrix.det_mul, Matrix.det_transpose]; ring
  have hquad : Pᵀ.mulVec u ⬝ᵥ B.adjugate.mulVec (Pᵀ.mulVec u) =
      P.det ^ 2 * (u ⬝ᵥ A.adjugate.mulVec u) := by
    have hPT : Pᵀ.mulVec u = u ᵥ* P := by
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    calc
      Pᵀ.mulVec u ⬝ᵥ B.adjugate.mulVec (Pᵀ.mulVec u)
          = (u ᵥ* P) ⬝ᵥ B.adjugate.mulVec (Pᵀ.mulVec u) := by rw [hPT]
      _ = u ⬝ᵥ P.mulVec (B.adjugate.mulVec (Pᵀ.mulVec u)) := (Matrix.dotProduct_mulVec u P _).symm
      _ = u ⬝ᵥ (P * B.adjugate * Pᵀ).mulVec u := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = u ⬝ᵥ ((P.det ^ 2) • A.adjugate).mulVec u := by
          rw [mul_adjugate_mul_transpose_of_congr A P hA hP]
      _ = P.det ^ 2 * (u ⬝ᵥ A.adjugate.mulVec u) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  unfold discQuadVal
  rw [hquad, hBdet]
  congr 1
  have hPC : (P.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hP
  have hAC : (A.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hA
  simp only [Int.cast_mul, Int.cast_pow]
  field_simp [hPC, hAC]

/-- Congruence `B = Pᵀ * A * P` preserves symmetry and evenness. -/
lemma congr_isSymm_and_even {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (P : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (heven : ∀ i, Even (A i i)) :
    (Pᵀ * A * P).IsSymm ∧ ∀ i, Even ((Pᵀ * A * P) i i) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hsym.eq, Matrix.mul_assoc]
  · intro i
    have hval : (Pᵀ * A * P) i i =
        P.mulVec (Pi.single i 1) ⬝ᵥ A.mulVec (P.mulVec (Pi.single i 1)) := by
      have h1 : (Pᵀ * A * P) i i = Pi.single i 1 ⬝ᵥ (Pᵀ * A * P).mulVec (Pi.single i 1) := by
        simp [Matrix.mulVec_single]
      rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (Pi.single i 1) Pᵀ, Matrix.vecMul_transpose]
    rw [hval]
    exact quad_even_of_symm_diag_even A hsym heven _

private lemma sum_comp_surjective_hom {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [Fintype G₁] [Fintype G₂] [DecidableEq G₂]
    (proj : G₁ →+ G₂) (hsurj : Function.Surjective proj) (f : G₂ → ℂ) :
    Fintype.card G₁ =
      (Finset.univ.filter (fun g : G₁ ↦ proj g = 0)).card * Fintype.card G₂ ∧
    ∑ g : G₁, f (proj g) =
      ((Finset.univ.filter (fun g : G₁ ↦ proj g = 0)).card : ℂ) * ∑ y : G₂, f y := by
  have hfiber_card : ∀ y : G₂,
      (Finset.univ.filter (fun g : G₁ ↦ proj g = y)).card =
        (Finset.univ.filter (fun g : G₁ ↦ proj g = 0)).card := fun y ↦ by
    obtain ⟨g₀, hg₀⟩ := hsurj y
    refine Finset.card_bij (fun g _ ↦ g - g₀) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [map_sub, hg, hg₀, sub_self]
    · intro _ _ _ _ heq; exact sub_left_injective heq
    · intro k hk
      refine ⟨k + g₀, ?_, add_sub_cancel_right k g₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [map_add, hk, hg₀, zero_add]
  have hcard : Fintype.card G₁ =
      (Finset.univ.filter (fun g : G₁ ↦ proj g = 0)).card * Fintype.card G₂ := by
    have h1 : Fintype.card G₁ =
        ∑ y : G₂, (Finset.univ.filter (fun g : G₁ ↦ proj g = y)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (f := fun g : G₁ ↦ proj g)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [h1]
    simp_rw [hfiber_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hsum : ∑ g : G₁, f (proj g) =
      ((Finset.univ.filter (fun g : G₁ ↦ proj g = 0)).card : ℂ) * ∑ y : G₂, f y := by
    have h1 : ∑ g : G₁, f (proj g) =
        ∑ y : G₂, ∑ g ∈ Finset.univ.filter (fun g : G₁ ↦ proj g = y), f (proj g) :=
      (Finset.sum_fiberwise_of_maps_to (g := fun g : G₁ ↦ proj g)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
        (fun g ↦ f (proj g))).symm
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hconst : ∑ g ∈ Finset.univ.filter (fun g : G₁ ↦ proj g = y), f (proj g) =
        ∑ _g ∈ Finset.univ.filter (fun g : G₁ ↦ proj g = y), f y :=
      Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfiber_card y]
  exact ⟨hcard, hsum⟩

/-- The isotropic overlattice subgroup `range (Pᵀ * A) / range (Pᵀ * A * P)` inside
`DiscriminantGroup (Pᵀ * A * P)`. -/
def overlatticeSubgroup {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ) :
    AddSubgroup (DiscriminantGroup (Pᵀ * A * P)) :=
  ((LinearMap.range (Matrix.mulVecLin (Pᵀ * A))).map
    (Submodule.mkQ (discSubmodule (Pᵀ * A * P)))).toAddSubgroup

/-- The orthogonal complement subgroup `range Pᵀ / range (Pᵀ * A * P)` inside
`DiscriminantGroup (Pᵀ * A * P)`. -/
def overlatticePerpSubgroup {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ) :
    AddSubgroup (DiscriminantGroup (Pᵀ * A * P)) :=
  ((LinearMap.range (Matrix.mulVecLin Pᵀ)).map
    (Submodule.mkQ (discSubmodule (Pᵀ * A * P)))).toAddSubgroup

private lemma overlatticeSubgroup_isotropic {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (heven : ∀ i, Even (A i i)) (hA : A.det ≠ 0) (hP : P.det ≠ 0)
    {h : DiscriminantGroup (Pᵀ * A * P)} (hh : h ∈ overlatticeSubgroup A P) :
    discChar (Pᵀ * A * P) h = 1 := by
  obtain ⟨hBsym, hBeven⟩ := congr_isSymm_and_even P hsym heven
  have hBdet : (Pᵀ * A * P).det ≠ 0 := by
    simp only [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hP hA) hP
  rcases hh with ⟨v, ⟨w, rfl⟩, rfl⟩
  change discChar (Pᵀ * A * P) (Submodule.Quotient.mk ((Pᵀ * A).mulVec w)) = 1
  rw [discChar_mk hBsym hBeven hBdet, ← Matrix.mulVec_mulVec,
    discQuadVal_congr_transpose_mulVec A P hA hP (A.mulVec w)]
  have h0 := discQuadVal_add_mulVec hsym heven hA 0 w
  rw [zero_add] at h0
  rw [h0]
  simp [discQuadVal]

private lemma discBilin_overlattice_eq_one_iff {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (hA : A.det ≠ 0) (hP : P.det ≠ 0) (x w : Fin n → ℤ) :
    discBilin (Pᵀ * A * P) (Submodule.Quotient.mk x)
        (Submodule.Quotient.mk ((Pᵀ * A).mulVec w)) = 1 ↔
      P.det ∣ x ⬝ᵥ P.adjugate.mulVec w := by
  set B := Pᵀ * A * P
  have hBsym : B.IsSymm := by
    rw [Matrix.IsSymm, show B = Pᵀ * A * P from rfl, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hsym.eq, Matrix.mul_assoc]
  have hBdet_eq : B.det = P.det ^ 2 * A.det := by
    simp only [B, Matrix.det_mul, Matrix.det_transpose]; ring
  have hBdet : B.det ≠ 0 := by rw [hBdet_eq]; exact mul_ne_zero (pow_ne_zero 2 hP) hA
  have hPC : (P.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hP
  have hAC : (A.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have hbilin : discBilin B (Submodule.Quotient.mk x) (Submodule.Quotient.mk ((Pᵀ * A).mulVec w)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((x ⬝ᵥ P.adjugate.mulVec w : ℤ) : ℂ) / (P.det : ℂ)) := by
    rw [discBilin_mk hBsym hBdet]
    unfold discBilinVal
    congr 1
    have hdot : x ⬝ᵥ B.adjugate.mulVec ((Pᵀ * A).mulVec w) =
        (P.det * A.det) * (x ⬝ᵥ P.adjugate.mulVec w) := by
      rw [Matrix.mulVec_mulVec, adjugate_mul_transpose_mul_of_congr A P hP,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hdot, hBdet_eq]
    simp only [Int.cast_mul, Int.cast_pow]
    field_simp [hPC, hAC]
  rw [hbilin, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpiI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hC : ((x ⬝ᵥ P.adjugate.mulVec w : ℤ) : ℂ) = (P.det : ℂ) * (k : ℂ) := by
      have hk' : 2 * (Real.pi : ℂ) * Complex.I * ((x ⬝ᵥ P.adjugate.mulVec w : ℤ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * ((P.det : ℂ) * (k : ℂ)) := by
        have h1 := congrArg (· * (P.det : ℂ)) hk
        rw [div_mul_cancel₀ _ hPC] at h1
        linear_combination h1
      exact mul_left_cancel₀ hpiI hk'
    exact_mod_cast hC
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    simp only [Int.cast_mul]
    field_simp [hPC]

private lemma forall_discBilin_overlatticeSubgroup_eq_one_iff {n : ℕ}
    (A P : Matrix (Fin n) (Fin n) ℤ) (hsym : A.IsSymm) (hA : A.det ≠ 0) (hP : P.det ≠ 0)
    (x : DiscriminantGroup (Pᵀ * A * P)) :
    (∀ h ∈ overlatticeSubgroup A P, discBilin (Pᵀ * A * P) x h = 1) ↔
      x ∈ overlatticePerpSubgroup A P := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  constructor
  · intro horth
    have hdvd : ∀ j : Fin n, P.det ∣ ((P.adjugate)ᵀ.mulVec x) j := fun j ↦ by
      have hw := (discBilin_overlattice_eq_one_iff A P hsym hA hP x (Pi.single j 1)).mp
        (horth _ ⟨(Pᵀ * A).mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩, rfl⟩)
      have hdot : x ⬝ᵥ P.adjugate.mulVec (Pi.single j 1) = ((P.adjugate)ᵀ.mulVec x) j := by
        rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one, ← Matrix.vecMul_transpose,
          Matrix.transpose_transpose]
      rwa [hdot] at hw
    choose u hu using hdvd
    have hu_vec : (P.adjugate)ᵀ.mulVec x = P.det • u := by ext j; exact hu j
    have hx_eq : x = Pᵀ.mulVec u := by
      have h1 := congrArg Pᵀ.mulVec hu_vec
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.adjugate_mul,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul] at h1
      ext i
      have hi := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ hP hi
    exact ⟨x, ⟨u, hx_eq.symm⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, hqv⟩ h hh
    rcases hh with ⟨_, ⟨w, rfl⟩, rfl⟩
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq (discSubmodule (Pᵀ * A * P))).mp hqv.symm
    have hx_eq : x = Pᵀ.mulVec (u + (A * P).mulVec z) := by
      have h1 : x = Pᵀ.mulVec u + (Pᵀ * A * P).mulVec z := eq_add_of_sub_eq' hz.symm
      rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
    change discBilin (Pᵀ * A * P) (Submodule.Quotient.mk x)
      (Submodule.Quotient.mk ((Pᵀ * A).mulVec w)) = 1
    apply (discBilin_overlattice_eq_one_iff A P hsym hA hP x w).mpr
    rw [hx_eq]
    refine ⟨(u + (A * P).mulVec z) ⬝ᵥ w, ?_⟩
    have hPT : Pᵀ.mulVec (u + (A * P).mulVec z) = (u + (A * P).mulVec z) ᵥ* P := by
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    rw [hPT, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

private lemma sum_overlatticePerp_eq_sum_mul {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    [Fintype (DiscriminantGroup (Pᵀ * A * P))] [Fintype (DiscriminantGroup (A * P))]
    (hsym : A.IsSymm) (heven : ∀ i, Even (A i i)) (hA : A.det ≠ 0) (hP : P.det ≠ 0)
    [DecidablePred (· ∈ overlatticePerpSubgroup A P)]
    (hsub : discSubmodule (A * P) ≤ discSubmodule A) :
    ∑ x ∈ Finset.univ.filter (· ∈ overlatticePerpSubgroup A P), discChar (Pᵀ * A * P) x =
      ∑ q : DiscriminantGroup (A * P), discChar A ((Submodule.factor hsub) q) := by
  set B := Pᵀ * A * P
  obtain ⟨hBsym, hBeven⟩ := congr_isSymm_and_even P hsym heven
  have hBdet : B.det ≠ 0 := by
    simp only [B, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hP hA) hP
  let ψ_lin : (Fin n → ℤ) →ₗ[ℤ] DiscriminantGroup B :=
    (Submodule.mkQ (discSubmodule B)).comp (Matrix.mulVecLin Pᵀ)
  have hker_ψ : discSubmodule (A * P) ≤ LinearMap.ker ψ_lin := by
    rintro _ ⟨v, rfl⟩
    change Submodule.Quotient.mk (p := discSubmodule B) (Pᵀ.mulVec ((A * P).mulVec v)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨v, by simp only [Matrix.mulVecLin_apply, B, Matrix.mul_assoc, Matrix.mulVec_mulVec]⟩
  let ψ : DiscriminantGroup (A * P) →ₗ[ℤ] DiscriminantGroup B :=
    Submodule.liftQ (discSubmodule (A * P)) ψ_lin hker_ψ
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using Submodule.Quotient.induction_on with | _ u =>
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero (discSubmodule B)).mp hq
    have hP_T_det : Pᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hu : u = (A * P).mulVec v := by
      apply mulVec_injective_of_det_ne_zero hP_T_det
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      exact hv.symm
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨v, hu.symm⟩
  refine (Finset.sum_bij (fun q _ ↦ ψ q) ?_ ?_ ?_ ?_).symm
  · intro q _
    induction q using Submodule.Quotient.induction_on with | _ u =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Pᵀ.mulVec u, ⟨u, rfl⟩, rfl⟩
  · intro _ _ _ _ h; exact hψ_inj h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨Submodule.Quotient.mk u, Finset.mem_univ _, rfl⟩
  · intro q _
    induction q using Submodule.Quotient.induction_on with | _ u =>
    change discChar A (Submodule.Quotient.mk u) =
      discChar B (Submodule.Quotient.mk (Pᵀ.mulVec u))
    rw [discChar_mk hsym heven hA, discChar_mk hBsym hBeven hBdet,
      discQuadVal_congr_transpose_mulVec A P hA hP u]

/-- **Overlattice Gauss-sum invariance.**
For any even symmetric nonsingular integer matrix `A` and any nonsingular integer matrix `P`,
setting `B := Pᵀ * A * P`, the discriminant Gauss sum scales by `P.det.natAbs`:
`∑ᶠ x : DiscriminantGroup (Pᵀ * A * P), discChar (Pᵀ * A * P) x =
  P.det.natAbs * ∑ᶠ y : DiscriminantGroup A, discChar A y`. -/
theorem overlattice_gauss_sum {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (heven : ∀ i, Even (A i i)) (hA : A.det ≠ 0) (hP : P.det ≠ 0) :
    ∑ᶠ x : DiscriminantGroup (Pᵀ * A * P), discChar (Pᵀ * A * P) x =
      (P.det.natAbs : ℂ) * ∑ᶠ y : DiscriminantGroup A, discChar A y := by
  classical
  set B := Pᵀ * A * P
  obtain ⟨hBsym, hBeven⟩ := congr_isSymm_and_even P hsym heven
  have hBdet : B.det ≠ 0 := by
    simp only [B, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hP hA) hP
  have hAP_det : (A * P).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hP
  let _ : Fintype (DiscriminantGroup A) := @Fintype.ofFinite _ (finite_discriminantGroup A hA)
  let _ : Fintype (DiscriminantGroup B) := @Fintype.ofFinite _ (finite_discriminantGroup B hBdet)
  let _ : Fintype (DiscriminantGroup (A * P)) :=
    @Fintype.ofFinite _ (finite_discriminantGroup (A * P) hAP_det)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let H := overlatticeSubgroup A P
  let Hp := overlatticePerpSubgroup A P
  let Hfin : Finset (DiscriminantGroup B) := Finset.univ.filter (· ∈ H)
  have hH_ne : (Hfin.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, H.zero_mem⟩⟩).ne'
  have hsum_perp : ∑ x : DiscriminantGroup B, discChar B x =
      ∑ x ∈ Finset.univ.filter (· ∈ Hp), discChar B x := by
    refine sum_eq_sum_perp Hfin (discChar B) (discBilin B) (· ∈ Hp) hH_ne ?_ ?_
    · intro x h hh
      rw [discChar_add hBsym hBeven hBdet,
        overlatticeSubgroup_isotropic A P hsym heven hA hP (Finset.mem_filter.mp hh).2, mul_one]
    · intro x
      rw [discBilin_sum_subgroup hBsym hBdet H x]
      have horth := forall_discBilin_overlatticeSubgroup_eq_one_iff A P hsym hA hP x
      by_cases hmem : x ∈ Hp
      · rw [if_pos hmem, if_pos (horth.mpr hmem)]
      · rw [if_neg hmem, if_neg (fun h ↦ hmem (horth.mp h))]
  have hsub : discSubmodule (A * P) ≤ discSubmodule A := by
    rintro _ ⟨v, rfl⟩
    exact ⟨P.mulVec v, by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
  rw [hsum_perp, sum_overlatticePerp_eq_sum_mul A P hsym heven hA hP hsub]
  let proj : DiscriminantGroup (A * P) →+ DiscriminantGroup A :=
    (Submodule.factor hsub).toAddMonoidHom
  obtain ⟨hcard_eq, hsum_eq⟩ :=
    sum_comp_surjective_hom proj (Submodule.factor_surjective hsub) (discChar A)
  rw [show (∑ q : DiscriminantGroup (A * P), discChar A ((Submodule.factor hsub) q)) =
      ∑ q : DiscriminantGroup (A * P), discChar A (proj q) from rfl, hsum_eq]
  have hker_card :
      (Finset.univ.filter (fun q : DiscriminantGroup (A * P) ↦ proj q = 0)).card =
        P.det.natAbs := by
    have h1 : Fintype.card (DiscriminantGroup (A * P)) = A.det.natAbs * P.det.natAbs := by
      rw [card_discriminantGroup (A * P) hAP_det, Matrix.det_mul, Int.natAbs_mul]
    rw [h1, card_discriminantGroup A hA] at hcard_eq
    have hA_pos : 0 < A.det.natAbs := Int.natAbs_pos.mpr hA
    nlinarith
  rw [hker_card]

/-! ### Milgram's formula for even positive-definite lattices -/

/-- **Milgram's formula for even positive-definite integer lattices.**
For any symmetric, even, positive-definite integer Gram matrix `A : Matrix (Fin n) (Fin n) ℤ`,
`∑ᶠ x : DiscriminantGroup A, discChar A x = √(A.det) * Complex.exp (n * π * I / 4)`. -/
theorem milgram_even_posdef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (heven : ∀ i, Even (A i i))
    (hpos : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A.mulVec v) :
    ∑ᶠ x : DiscriminantGroup A, discChar A x =
      (Real.sqrt (A.det : ℝ) : ℂ) * Complex.exp ((n : ℂ) * Real.pi * Complex.I / 4) := by
  have hAdet : A.det ≠ 0 := (det_pos_of_symm_pos A hsym hpos).ne'
  obtain ⟨P, m, hP_det, hm_pos, hPAP⟩ := exists_even_orth_sublattice A hsym heven hpos
  set D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun i ↦ 2 * (m i : ℤ))
  have hover : ∑ᶠ x : DiscriminantGroup D, discChar D x =
      (P.det.natAbs : ℂ) * ∑ᶠ y : DiscriminantGroup A, discChar A y := by
    rw [← hPAP]
    exact overlattice_gauss_sum A P hsym heven hAdet hP_det
  have hsqrt_D : (Real.sqrt (D.det : ℝ) : ℂ) =
      (P.det.natAbs : ℂ) * (Real.sqrt (A.det : ℝ) : ℂ) := by
    have hDdet_eq : D.det = P.det ^ 2 * A.det := by
      have h := congrArg Matrix.det hPAP
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
      linarith
    have hDdet_real : (D.det : ℝ) = (P.det.natAbs : ℝ) ^ 2 * (A.det : ℝ) := by
      rw [hDdet_eq, Int.cast_mul, Int.cast_pow,
        show (P.det : ℝ) ^ 2 = (P.det.natAbs : ℝ) ^ 2 by
          rw [← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast]]
    rw [hDdet_real, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    push_cast; rfl
  have hP_ne : (P.det.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hP_det)
  apply mul_left_cancel₀ hP_ne
  rw [← hover, milgram_diagonal m hm_pos, hsqrt_D, mul_assoc]

/-- **Milgram's formula (`Matrix.PosDef` form).**
For any even integer matrix `A : Matrix (Fin n) (Fin n) ℤ` whose real coercion is `Matrix.PosDef`,
`∑ᶠ x : DiscriminantGroup A, discChar A x = √(A.det) * Complex.exp (n * π * I / 4)`. -/
theorem milgram_even_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (heven : ∀ i, Even (A i i)) :
    ∑ᶠ x : DiscriminantGroup A, discChar A x =
      (Real.sqrt (A.det : ℝ) : ℂ) * Complex.exp ((n : ℂ) * Real.pi * Complex.I / 4) := by
  obtain ⟨hsym, hpos⟩ := isSymm_and_pos_of_posDef A hpd
  exact milgram_even_posdef A hsym heven hpos

end Matrix
