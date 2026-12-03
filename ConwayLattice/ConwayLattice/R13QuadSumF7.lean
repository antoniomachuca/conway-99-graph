/-
  ConwayLattice/R13QuadSumF7.lean

  M2: Gauss sum of an arbitrary nondegenerate symmetric quadratic form over `F₇^k`.
  Reuses `ConwayLattice.R13Oddity` (`Root7`, `e7`, `gauss7`, `chi7`, `diag_gauss7`) with zero
  duplication.

  Main results:
  * `exists_congruent_diagonal`: every symmetric matrix over `ZMod 7` is congruent to a diagonal
    matrix.
  * `quad_gauss7`:
      `∑ y : Fin k → ZMod 7, e7 ζ (y ⬝ᵥ M.mulVec y) = (chi7 M.det : R) * gauss7 ζ ^ k`
  * `quad_gauss7_two`:
      `∑ y : Fin k → ZMod 7, e7 ζ (2 * (y ⬝ᵥ M.mulVec y)) = (chi7 M.det : R) * gauss7 ζ ^ k`

  Status: PROVED (classical), axioms `[propext, Classical.choice, Quot.sound]`.
  Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`.
-/

import ConwayLattice.R13Oddity
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ConwayLattice
namespace R13QuadSumF7

open Finset Matrix ConwayLattice.R13Oddity

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Every symmetric matrix `M` over `ZMod 7` is congruent to a diagonal matrix `Pᵀ * M * P`
with `P.det ≠ 0`. -/
theorem exists_congruent_diagonal {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 7))
    (hM : M.IsSymm) :
    ∃ (P : Matrix (Fin k) (Fin k) (ZMod 7)) (d : Fin k → ZMod 7),
      P.det ≠ 0 ∧ Pᵀ * M * P = Matrix.diagonal d := by
  let B : LinearMap.BilinForm (ZMod 7) (Fin k → ZMod 7) := Matrix.toBilin' M
  have hB_apply : ∀ x y, B x y = x ⬝ᵥ M.mulVec y := fun x y => Matrix.toBilin'_apply' M x y
  have hB : LinearMap.IsSymm B := ⟨fun x y => by
    rw [hB_apply, hB_apply, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      hM.eq]
    rfl⟩
  let _ : Invertible (2 : ZMod 7) := ⟨4, by decide, by decide⟩
  obtain ⟨v0, hv0⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  let efin : Fin (Module.finrank (ZMod 7) (Fin k → ZMod 7)) ≃ Fin k :=
    finCongr (Module.finrank_fin_fun (ZMod 7))
  let v : Module.Basis (Fin k) (ZMod 7) (Fin k → ZMod 7) := v0.reindex efin
  have hv : ∀ i j : Fin k, i ≠ j → B (v i) (v j) = 0 := by
    intro i j hij
    simpa [v] using hv0 (i := efin.symm i) (j := efin.symm j) (fun h => hij (efin.symm.injective h))
  let P : Matrix (Fin k) (Fin k) (ZMod 7) :=
    LinearMap.toMatrix (Pi.basisFun (ZMod 7) (Fin k)) (Pi.basisFun (ZMod 7) (Fin k))
      v.equivFun.symm.toLinearMap
  have hP_mulVec : ∀ x : Fin k → ZMod 7, P.mulVec x = v.equivFun.symm x := by
    intro x
    exact LinearMap.toMatrix_mulVec_repr (Pi.basisFun (ZMod 7) (Fin k))
      (Pi.basisFun (ZMod 7) (Fin k)) v.equivFun.symm.toLinearMap x
  have hP_det : P.det ≠ 0 :=
    (LinearEquiv.isUnit_det v.equivFun.symm (Pi.basisFun (ZMod 7) (Fin k))
      (Pi.basisFun (ZMod 7) (Fin k))).ne_zero
  let d : Fin k → ZMod 7 := fun i => B (v i) (v i)
  refine ⟨P, d, hP_det, ?_⟩
  ext i j
  have hcol : ∀ t : Fin k, P.mulVec (Pi.single t 1) = v t := by
    intro t
    rw [hP_mulVec]
    simp
  have hentry : (Pᵀ * M * P) i j = B (v i) (v j) := by
    have h1 : (Pᵀ * M * P) i j = Pi.single i 1 ⬝ᵥ (Pᵀ * M * P).mulVec (Pi.single j 1) := by
      simp [Matrix.mulVec_single]
    rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hcol i, hcol j, hB_apply]
  rw [hentry, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij; rfl
  · exact hv i j hij

/-- **M2 (Primary Theorem):** For any symmetric nonsingular matrix `M` over `ZMod 7` and any
primitive 7th root of unity `ζ` in a commutative ring `R`,
`∑ y : Fin k → ZMod 7, e7 ζ (y ⬝ᵥ M.mulVec y) = (chi7 M.det : R) * gauss7 ζ ^ k`. -/
theorem quad_gauss7 {R : Type*} [CommRing R] {ζ : R} (hζ : Root7 ζ) {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (ZMod 7)) (hM : M.IsSymm) (hdet : M.det ≠ 0) :
    ∑ y : Fin k → ZMod 7, e7 ζ (y ⬝ᵥ M.mulVec y) =
      (chi7 M.det : R) * gauss7 ζ ^ k := by
  obtain ⟨P, d, hP_det, hdiag⟩ := exists_congruent_diagonal M hM
  have hprod_d : ∏ i : Fin k, d i = P.det * P.det * M.det := by
    have h := congrArg Matrix.det hdiag
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h
    rw [← h]; ring
  have hd_ne : ∀ i : Fin k, d i ≠ 0 := by
    intro i hi
    have hzero : ∏ j : Fin k, d j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hprod_d] at hzero
    exact mul_ne_zero (mul_ne_zero hP_det hP_det) hdet hzero
  have hchi : ∏ i : Fin k, (chi7 (d i) : R) = (chi7 M.det : R) := by
    rw [← Int.cast_prod, ← chi7_prod, hprod_d, chi7_mul, chi7_sq_of_ne_zero P.det hP_det, one_mul]
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det
  let e : (Fin k → ZMod 7) ≃ (Fin k → ZMod 7) :=
    { toFun := P.mulVec
      invFun := P⁻¹.mulVec
      left_inv := fun x => by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mulVec]
      right_inv := fun x => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mulVec] }
  have he_apply : ∀ x, e x = P.mulVec x := fun _ => rfl
  have hsum_eq :
      ∑ y : Fin k → ZMod 7, e7 ζ (y ⬝ᵥ M.mulVec y) =
        ∑ x : Fin k → ZMod 7, e7 ζ (∑ i : Fin k, d i * (x i * x i)) := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [he_apply]
    calc
      P.mulVec x ⬝ᵥ M.mulVec (P.mulVec x)
          = x ⬝ᵥ (Pᵀ * M * P).mulVec x := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec x Pᵀ, Matrix.vecMul_transpose]
      _ = x ⬝ᵥ (Matrix.diagonal d).mulVec x := by rw [hdiag]
      _ = ∑ i : Fin k, d i * (x i * x i) := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
  rw [hsum_eq, diag_gauss7 hζ d hd_ne, hchi]

/-- **M2 (Scaled by 2):** Since `chi7 2 = 1`, replacing `Q'(y)` by `2 * Q'(y)` leaves the Gauss sum
unchanged. -/
theorem quad_gauss7_two {R : Type*} [CommRing R] {ζ : R} (hζ : Root7 ζ) {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (ZMod 7)) (hM : M.IsSymm) (hdet : M.det ≠ 0) :
    ∑ y : Fin k → ZMod 7, e7 ζ (2 * (y ⬝ᵥ M.mulVec y)) =
      (chi7 M.det : R) * gauss7 ζ ^ k := by
  have h2M_symm : ((2 : ZMod 7) • M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, hM.eq]
  have h2_ne : (2 : ZMod 7) ≠ 0 := by decide
  have h2M_det : ((2 : ZMod 7) • M).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero k h2_ne) hdet
  have h := quad_gauss7 hζ ((2 : ZMod 7) • M) h2M_symm h2M_det
  rw [Matrix.det_smul, Fintype.card_fin, chi7_mul, chi7_two_pow k, one_mul] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

end R13QuadSumF7
end ConwayLattice

#print axioms ConwayLattice.R13QuadSumF7.exists_congruent_diagonal
#print axioms ConwayLattice.R13QuadSumF7.quad_gauss7
#print axioms ConwayLattice.R13QuadSumF7.quad_gauss7_two
