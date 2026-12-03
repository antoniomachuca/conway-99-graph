/-
Copyright (c) 2026 Antonio Machuca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Machuca
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring

/-!
# Orthogonal Even Sublattices of Positive-Definite Integer Matrices

This file constructs full-rank orthogonal sublattices of symmetric positive-definite integer
Gram matrices and proves determinant positivity and diagonal Gauss-sum factorization.

## Main results

* `Matrix.quad_even_of_symm_diag_even`: if `A` is symmetric with even diagonal, then
  `x ⬝ᵥ A.mulVec x` is even for every integer vector `x`.
* `Matrix.exists_orth_sublattice`: every symmetric positive-definite integer matrix `A` admits
  a nonsingular integer matrix `P` with `Pᵀ * A * P = Matrix.diagonal d` and `∀ i, 0 < d i`.
* `Matrix.det_pos_of_symm_pos` and `Matrix.det_pos_of_posDef`: every positive-definite integer
  matrix has strictly positive determinant.
* `Matrix.isSymm_and_pos_of_posDef`: extracts integer symmetry and integer positivity from
  `(A.map (Int.cast : ℤ → ℝ)).PosDef`.
* `Matrix.exists_even_orth_sublattice`: an even positive-definite integer matrix admits a
  full-rank sublattice with `Pᵀ * A * P = Matrix.diagonal (fun i ↦ 2 * m i)` and `∀ i, 0 < m i`.
* `diag_gauss_sum_factor`: factorization of an `n`-dimensional diagonal quadratic Gauss sum into
  a product of `n` one-dimensional sums.

## References

* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter II and Appendix 4.
-/

@[expose] public section

open Finset Matrix

namespace Matrix

/-- If `A` is a symmetric integer matrix with even diagonal entries, then `x ⬝ᵥ A.mulVec x` is
even for every integer vector `x`. -/
theorem quad_even_of_symm_diag_even {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hSymm : A.IsSymm) (hEven : ∀ i, Even (A i i)) (x : Fin n → ℤ) :
    Even (x ⬝ᵥ A.mulVec x) := by
  have hexpand : x ⬝ᵥ A.mulVec x = ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexpand]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, x i * A i j * x j) =
        x i * A i i * x i +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), x i * A i j * x j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), x i * A i j * x j) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ i < j))
        (Finset.univ.filter (fun j : Fin n ↦ j < i)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact lt_asymm h1 h2
    have hunion : Finset.univ.erase i =
        Finset.univ.filter (fun j : Fin n ↦ i < j) ∪
          Finset.univ.filter (fun j : Fin n ↦ j < i) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_gt_or_lt
    rw [hunion, Finset.sum_union hdisj, add_assoc]
  have hlow :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), x i * A i j * x j) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), x i * A i j * x j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · have hji : A j i = A i j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm.eq i) j
      rw [hji]; ring
    · rfl
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) =
        (∑ i : Fin n, x i * A i i * x i) +
          2 * ∑ i : Fin n,
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), x i * A i j * x j := by
    simp_rw [hinner, Finset.sum_add_distrib]
    rw [hlow]
    ring
  rw [hsplit]
  refine Even.add ?_ (even_two_mul _)
  have hdiag_even : ∀ i : Fin n, Even (x i * A i i * x i) := fun i ↦ by
    obtain ⟨k, hk⟩ := hEven i
    exact ⟨x i * k * x i, by rw [hk]; ring⟩
  clear hsplit hlow hinner hexpand hSymm hEven
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hdiag_even a).add ih

private theorem exists_congruent_diagonal_rat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hM : M.IsSymm) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ),
      Q.det ≠ 0 ∧ Qᵀ * M * Q = Matrix.diagonal d := by
  let B : LinearMap.BilinForm ℚ (Fin n → ℚ) := Matrix.toBilin' M
  have hB_apply : ∀ x y, B x y = x ⬝ᵥ M.mulVec y := fun x y ↦ Matrix.toBilin'_apply' M x y
  have hB : LinearMap.IsSymm B := ⟨fun x y ↦ by
    rw [hB_apply, hB_apply, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      hM.eq]
    rfl⟩
  obtain ⟨v0, hv0⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  let efin : Fin (Module.finrank ℚ (Fin n → ℚ)) ≃ Fin n :=
    finCongr (Module.finrank_fin_fun ℚ)
  let v : Module.Basis (Fin n) ℚ (Fin n → ℚ) := v0.reindex efin
  have hv : ∀ i j : Fin n, i ≠ j → B (v i) (v j) = 0 := fun i j hij ↦ by
    simpa [v] using hv0 (i := efin.symm i) (j := efin.symm j) (fun h ↦ hij (efin.symm.injective h))
  let Q : Matrix (Fin n) (Fin n) ℚ :=
    LinearMap.toMatrix (Pi.basisFun ℚ (Fin n)) (Pi.basisFun ℚ (Fin n))
      v.equivFun.symm.toLinearMap
  have hQ_mulVec : ∀ x : Fin n → ℚ, Q.mulVec x = v.equivFun.symm x := fun x ↦
    LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℚ (Fin n))
      (Pi.basisFun ℚ (Fin n)) v.equivFun.symm.toLinearMap x
  have hQ_det : Q.det ≠ 0 :=
    (LinearEquiv.isUnit_det v.equivFun.symm (Pi.basisFun ℚ (Fin n))
      (Pi.basisFun ℚ (Fin n))).ne_zero
  refine ⟨Q, fun i ↦ B (v i) (v i), hQ_det, ?_⟩
  ext i j
  have hcol : ∀ t : Fin n, Q.mulVec (Pi.single t 1) = v t := fun t ↦ by rw [hQ_mulVec]; simp
  have hentry : (Qᵀ * M * Q) i j = B (v i) (v j) := by
    have h1 : (Qᵀ * M * Q) i j = Pi.single i 1 ⬝ᵥ (Qᵀ * M * Q).mulVec (Pi.single j 1) := by
      simp [Matrix.mulVec_single]
    rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hcol i, hcol j, hB_apply]
  rw [hentry, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij; rfl
  · exact hv i j hij

private lemma clear_denoms_rat_matrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (D : ℕ) (P : Matrix (Fin n) (Fin n) ℤ),
      0 < D ∧ P.map (Int.cast : ℤ → ℚ) = (D : ℚ) • Q := by
  let D : ℕ := ∏ p : Fin n × Fin n, (Q p.1 p.2).den
  have hD_pos : 0 < D := Finset.prod_pos fun p _ ↦ (Q p.1 p.2).den_pos
  have hdvd : ∀ i j : Fin n, (Q i j).den ∣ D := fun i j ↦
    Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))
  let P : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦ (Q i j).num * ((D / (Q i j).den : ℕ) : ℤ)
  refine ⟨D, P, hD_pos, ?_⟩
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  have hden_ne : ((Q i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Q i j).den_nz
  have hmul : ((D / (Q i j).den : ℕ) : ℚ) * ((Q i j).den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (hdvd i j)
  calc
    ((P i j : ℤ) : ℚ)
        = ((Q i j).num : ℚ) * ((D / (Q i j).den : ℕ) : ℚ) := by
          dsimp only [P, Matrix.of_apply]
          rw [Int.cast_mul, Int.cast_natCast]
    _ = ((Q i j).num : ℚ) * ((D : ℚ) / ((Q i j).den : ℚ)) := by
          rw [← hmul, mul_div_cancel_right₀ _ hden_ne]
    _ = (D : ℚ) * (((Q i j).num : ℚ) / ((Q i j).den : ℚ)) := by ring
    _ = (D : ℚ) * Q i j := by rw [Rat.num_div_den]

/-- Every symmetric positive-definite integer Gram matrix admits an integer full-rank orthogonal
sublattice `Pᵀ * A * P = Matrix.diagonal d` with positive integer diagonal entries `d i > 0`. -/
theorem exists_orth_sublattice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hSymm : A.IsSymm) (hPos : ∀ x : Fin n → ℤ, x ≠ 0 → 0 < x ⬝ᵥ A.mulVec x) :
    ∃ (P : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
      P.det ≠ 0 ∧ (∀ i, 0 < d i) ∧ Pᵀ * A * P = Matrix.diagonal d := by
  let AQ : Matrix (Fin n) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  have hAQ_symm : AQ.IsSymm := by
    ext i j
    simpa [AQ, Matrix.transpose_apply] using
      congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hSymm.eq i) j)
  obtain ⟨Q, dQ, hQ_det, hQ_diag⟩ := exists_congruent_diagonal_rat AQ hAQ_symm
  obtain ⟨D, P, hD_pos, hP_map⟩ := clear_denoms_rat_matrix Q
  have hP_det : P.det ≠ 0 := by
    intro hzero
    have h1 : (P.map (Int.cast : ℤ → ℚ)).det = 0 := by
      have hdet_map : (P.map (Int.cast : ℤ → ℚ)).det = (P.det : ℚ) :=
        (RingHom.map_det (Int.castRingHom ℚ) P).symm
      rw [hdet_map, hzero, Int.cast_zero]
    rw [hP_map, Matrix.det_smul, Fintype.card_fin] at h1
    exact mul_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr hD_pos.ne')) hQ_det h1
  have hPAP_map : (Pᵀ * A * P).map (Int.cast : ℤ → ℚ) =
      Matrix.diagonal (fun i ↦ (D : ℚ) ^ 2 * dQ i) := by
    have h1 : (Pᵀ * A * P).map (Int.cast : ℤ → ℚ) =
        (P.map (Int.cast : ℤ → ℚ))ᵀ * AQ * (P.map (Int.cast : ℤ → ℚ)) := by
      ext i j; simp [AQ, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    rw [h1, hP_map, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, ← sq, hQ_diag]
    ext i j; simp [Matrix.diagonal_apply]
  have hoff : ∀ i j : Fin n, i ≠ j → (Pᵀ * A * P) i j = 0 := fun i j hij ↦ by
    have h := congrFun (congrFun hPAP_map i) j
    simp only [Matrix.map_apply, Matrix.diagonal_apply, if_neg hij] at h
    exact Int.cast_eq_zero.mp h
  have hdiag_pos : ∀ i : Fin n, 0 < (Pᵀ * A * P) i i := by
    intro i
    have hcol_ne : P.mulVec (Pi.single i 1) ≠ 0 := fun hzero ↦
      hP_det <| Matrix.det_eq_zero_of_column_eq_zero i fun r ↦ by
        simpa [Matrix.mulVec_single] using congrFun hzero r
    have hval : (Pᵀ * A * P) i i =
        P.mulVec (Pi.single i 1) ⬝ᵥ A.mulVec (P.mulVec (Pi.single i 1)) := by
      have h1 : (Pᵀ * A * P) i i = Pi.single i 1 ⬝ᵥ (Pᵀ * A * P).mulVec (Pi.single i 1) := by
        simp [Matrix.mulVec_single]
      rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (Pi.single i 1) Pᵀ, Matrix.vecMul_transpose]
    rw [hval]
    exact hPos _ hcol_ne
  refine ⟨P, fun i ↦ (Pᵀ * A * P) i i, hP_det, hdiag_pos, ?_⟩
  ext i j
  rw [Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij; rfl
  · exact hoff i j hij

/-- Every symmetric positive-definite integer matrix has strictly positive determinant. -/
theorem det_pos_of_symm_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hSymm : A.IsSymm) (hPos : ∀ x : Fin n → ℤ, x ≠ 0 → 0 < x ⬝ᵥ A.mulVec x) :
    0 < A.det := by
  obtain ⟨P, d, hP_det, hd_pos, hPAP⟩ := exists_orth_sublattice A hSymm hPos
  have hdet_eq : P.det ^ 2 * A.det = ∏ i : Fin n, d i := by
    have h := congrArg Matrix.det hPAP
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h
    linarith
  have hprod_pos : 0 < ∏ i : Fin n, d i := Finset.prod_pos fun i _ ↦ hd_pos i
  have hPsq_pos : 0 < P.det ^ 2 := sq_pos_of_ne_zero hP_det
  nlinarith

/-- Bridge from standard Mathlib `(A.map (Int.cast : ℤ → ℝ)).PosDef` to integer symmetry and
integer positive definiteness. -/
theorem isSymm_and_pos_of_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) :
    A.IsSymm ∧ ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A.mulVec v := by
  refine ⟨?_, ?_⟩
  · have hsymR : (A.map (Int.cast : ℤ → ℝ)).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp hpd.isHermitian
    ext i j
    have h := congrFun (congrFun hsymR.eq i) j
    simp only [Matrix.transpose_apply, Matrix.map_apply] at h
    exact Int.cast_injective h
  · intro v hv
    let vR : Fin n → ℝ := fun i ↦ (v i : ℝ)
    have hvR : vR ≠ 0 := fun h0 ↦ hv <| by
      ext i
      exact Int.cast_eq_zero.mp (congrFun h0 i)
    have hposR : 0 < star vR ⬝ᵥ (A.map (Int.cast : ℤ → ℝ)).mulVec vR :=
      hpd.dotProduct_mulVec_pos hvR
    have heq : star vR ⬝ᵥ (A.map (Int.cast : ℤ → ℝ)).mulVec vR =
        ((v ⬝ᵥ A.mulVec v : ℤ) : ℝ) := by
      simp [vR, dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul]
    rw [heq] at hposR
    exact_mod_cast hposR

/-- An integer matrix whose real coercion is `Matrix.PosDef` has strictly positive determinant. -/
theorem det_pos_of_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) : 0 < A.det := by
  obtain ⟨hSymm, hPos⟩ := isSymm_and_pos_of_posDef A hpd
  exact det_pos_of_symm_pos A hSymm hPos

/-- Every even, symmetric, positive-definite integer Gram matrix `A` admits a full-rank integer
matrix `P` (`P.det ≠ 0`) such that `Pᵀ * A * P = Matrix.diagonal (fun i ↦ 2 * m i)` with every
`m i > 0`. -/
theorem exists_even_orth_sublattice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hSymm : A.IsSymm) (hEven : ∀ i, Even (A i i))
    (hPos : ∀ x : Fin n → ℤ, x ≠ 0 → 0 < x ⬝ᵥ A.mulVec x) :
    ∃ (P : Matrix (Fin n) (Fin n) ℤ) (m : Fin n → ℕ),
      P.det ≠ 0 ∧ (∀ i, 0 < m i) ∧ Pᵀ * A * P = Matrix.diagonal (fun i ↦ 2 * (m i : ℤ)) := by
  obtain ⟨P, d, hP_det, hd_pos, hPAP⟩ := exists_orth_sublattice A hSymm hPos
  have hdiag_even : ∀ i : Fin n, Even (d i) := fun i ↦ by
    have h1 : d i = (Pᵀ * A * P) i i := by
      simpa [Matrix.diagonal_apply] using (congrFun (congrFun hPAP i) i).symm
    have hval : (Pᵀ * A * P) i i =
        P.mulVec (Pi.single i 1) ⬝ᵥ A.mulVec (P.mulVec (Pi.single i 1)) := by
      have h2 : (Pᵀ * A * P) i i = Pi.single i 1 ⬝ᵥ (Pᵀ * A * P).mulVec (Pi.single i 1) := by
        simp [Matrix.mulVec_single]
      rw [h2, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (Pi.single i 1) Pᵀ, Matrix.vecMul_transpose]
    rw [h1, hval]
    exact quad_even_of_symm_diag_even A hSymm hEven _
  let m : Fin n → ℕ := fun i ↦ (d i / 2).toNat
  have hm_eq : ∀ i : Fin n, d i = 2 * (m i : ℤ) := fun i ↦ by
    obtain ⟨k, hk⟩ := hdiag_even i
    have hpos := hd_pos i
    have hk_pos : 0 < k := by omega
    have hdiv : d i / 2 = k := by omega
    dsimp only [m]
    rw [hdiv, Int.toNat_of_nonneg hk_pos.le]
    omega
  have hm_pos : ∀ i : Fin n, 0 < m i := fun i ↦ by
    have hpos := hd_pos i
    have heq := hm_eq i
    omega
  refine ⟨P, m, hP_det, hm_pos, ?_⟩
  rw [hPAP]
  congr 1
  ext i
  exact hm_eq i

/-- `Matrix.PosDef` form of `exists_even_orth_sublattice`. -/
theorem exists_even_orth_sublattice_of_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (hEven : ∀ i, Even (A i i)) :
    ∃ (P : Matrix (Fin n) (Fin n) ℤ) (m : Fin n → ℕ),
      P.det ≠ 0 ∧ (∀ i, 0 < m i) ∧ Pᵀ * A * P = Matrix.diagonal (fun i ↦ 2 * (m i : ℤ)) := by
  obtain ⟨hSymm, hPos⟩ := isSymm_and_pos_of_posDef A hpd
  exact exists_even_orth_sublattice A hSymm hEven hPos

end Matrix

/-- Factorization of an `n`-dimensional diagonal quadratic Gauss sum into the product of the
`n` one-dimensional Gauss sums. -/
theorem diag_gauss_sum_factor {n : ℕ} (m : Fin n → ℕ) :
    (∑ x : (i : Fin n) → Fin (2 * m i),
        Complex.exp (∑ i : Fin n,
          (Real.pi : ℂ) * Complex.I * ((x i : ℕ) : ℂ) ^ 2 / (2 * (m i : ℂ)))) =
      ∏ i : Fin n,
        ∑ r ∈ Finset.range (2 * m i),
          Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 / (2 * (m i : ℂ))) := by
  simp_rw [Complex.exp_sum]
  rw [← Fintype.prod_sum
    (fun (i : Fin n) (r : Fin (2 * m i)) ↦
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((r : ℕ) : ℂ) ^ 2 / (2 * (m i : ℂ))))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Fin.sum_univ_eq_sum_range
    (fun r : ℕ ↦ Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 / (2 * (m i : ℂ))))
    (2 * m i)
