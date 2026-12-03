/-
Copyright (c) 2026 Antonio Machuca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Machuca
-/
module

public import ConwayLattice.DiscriminantGroupMilgram
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Even Unimodular Rank Modulo 8 and van der Blij's Theorem

This file derives two classical consequences of Milgram's Gauss-sum formula for positive-definite
unimodular integer lattices:
1. Every even positive-definite unimodular integer lattice has rank divisible by `8`.
2. **van der Blij's theorem:** for any positive-definite unimodular integer lattice `A` and any
   characteristic vector `w` (`∀ x, xᵀ A x ≡ wᵀ A x (mod 2)`), one has `wᵀ A w ≡ n (mod 8)`.

## Main results

* `Matrix.even_unimodular_rank_dvd_eight` and `Matrix.even_unimodular_rank_dvd_eight_of_posDef`:
  if `A : Matrix (Fin n) (Fin n) ℤ` is even, positive-definite, and `A.det = 1`, then `8 ∣ n`.
* `Matrix.exists_index_two_even_sublattice`: every odd symmetric positive-definite unimodular
  lattice admits an index-2 even sublattice `B = Pᵀ * A * P` (`P.det = 2`, `B.det = 4`).
* `Matrix.odd_unimodular_discGroup_card_four`: the discriminant group of such an index-2 even
  sublattice has cardinality `4`.
* `Matrix.odd_unimodular_gauss_sum`: explicit evaluation of the 4-element discriminant Gauss sum
  of an index-2 even sublattice in terms of a characteristic vector `w`.
* `Matrix.van_der_blij_posdef` and `Matrix.van_der_blij_of_posDef`: van der Blij's theorem
  `((w ⬝ᵥ A.mulVec w : ℤ) : ZMod 8) = (n : ZMod 8)`.

## References

* F. van der Blij, *An invariant of quadratic forms mod 8*, Indag. Math. 21 (1959), 291–293.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter II and Appendix 4.
-/

@[expose] public section

open Complex Real Finset Matrix
open scoped Real

namespace Matrix

/-! ### Even unimodular rank modulo 8 -/

private lemma eight_dvd_of_exp_pi_mul_I_div_four_eq_one {z : ℤ}
    (h : Complex.exp ((z : ℂ) * Real.pi * Complex.I / 4) = 1) : (8 : ℤ) ∣ z := by
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have hC : (z : ℂ) * ((Real.pi : ℂ) * Complex.I) =
      (8 * (k : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by
    have h1 := congrArg (· * (4 : ℂ)) hk
    rw [div_mul_cancel₀ _ h4] at h1
    linear_combination h1
  have hzC : (z : ℂ) = 8 * (k : ℂ) := mul_right_cancel₀ hpiI hC
  exact_mod_cast hzC

/-- Every even, symmetric, positive-definite unimodular integer lattice has rank divisible by `8`.
-/
theorem even_unimodular_rank_dvd_eight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (heven : ∀ i, Even (A i i))
    (hpos : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A.mulVec v)
    (hdet : A.det = 1) : 8 ∣ n := by
  have hdet_ne : A.det ≠ 0 := by omega
  let _ : Fintype (DiscriminantGroup A) := @Fintype.ofFinite _ (finite_discriminantGroup A hdet_ne)
  have hcard1 : Fintype.card (DiscriminantGroup A) = 1 := by
    rw [card_discriminantGroup A hdet_ne, hdet]; rfl
  have _ : Subsingleton (DiscriminantGroup A) := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
  have hsum : ∑ᶠ x : DiscriminantGroup A, discChar A x = 1 := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_subsingleton _ 0, discChar_zero hsym heven hdet_ne]
  have hm := milgram_even_posdef A hsym heven hpos
  rw [hsum, hdet] at hm
  simp only [Int.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul] at hm
  have hdvd : (8 : ℤ) ∣ (n : ℤ) :=
    eight_dvd_of_exp_pi_mul_I_div_four_eq_one (by simpa using hm.symm)
  exact_mod_cast hdvd

/-- `Matrix.PosDef` form of `even_unimodular_rank_dvd_eight`. -/
theorem even_unimodular_rank_dvd_eight_of_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (heven : ∀ i, Even (A i i))
    (hdet : A.det = 1) : 8 ∣ n := by
  obtain ⟨hsym, hpos⟩ := isSymm_and_pos_of_posDef A hpd
  exact even_unimodular_rank_dvd_eight A hsym heven hpos hdet

/-! ### Even case of van der Blij's theorem -/

/-- Even case of van der Blij's theorem: when `A` is even unimodular positive-definite, any
characteristic vector `w` satisfies `8 ∣ w ⬝ᵥ A.mulVec w` and `w ⬝ᵥ A.mulVec w ≡ n (mod 8)`. -/
theorem van_der_blij_of_even {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (heven : ∀ i, Even (A i i))
    (hpos : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A.mulVec v) (hdet : A.det = 1)
    (w : Fin n → ℤ)
    (hw : ∀ x : Fin n → ℤ,
      ((x ⬝ᵥ A.mulVec x : ℤ) : ZMod 2) = ((w ⬝ᵥ A.mulVec x : ℤ) : ZMod 2)) :
    ((w ⬝ᵥ A.mulVec w : ℤ) : ZMod 8) = (n : ZMod 8) := by
  have h8n : 8 ∣ n := even_unimodular_rank_dvd_eight A hsym heven hpos hdet
  have hA_inv_left : A.adjugate * A = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
  have hsym_dot : ∀ u v : Fin n → ℤ, u ⬝ᵥ A.mulVec v = v ⬝ᵥ A.mulVec u := fun u v ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hsym.eq]
  have hAw_even : ∀ i : Fin n, 2 ∣ (A.mulVec w) i := fun i ↦ by
    obtain ⟨k, hk⟩ := quad_even_of_symm_diag_even A hsym heven (Pi.single i 1)
    have hzero : ((w ⬝ᵥ A.mulVec (Pi.single i 1) : ℤ) : ZMod 2) = 0 := by
      rw [← hw (Pi.single i 1), hk]; push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [show (k : ZMod 2) + (k : ZMod 2) = 2 * (k : ZMod 2) by ring, h2, zero_mul]
    have hdot : w ⬝ᵥ A.mulVec (Pi.single i 1) = (A.mulVec w) i := by
      rw [hsym_dot, dotProduct_comm, dotProduct_single, mul_one]
    rw [hdot] at hzero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hzero
  choose u hu using hAw_even
  have hw_eq : w = (2 : ℤ) • A.adjugate.mulVec u := by
    have hu_vec : A.mulVec w = (2 : ℤ) • u := by ext i; exact hu i
    have h1 := congrArg A.adjugate.mulVec hu_vec
    rwa [Matrix.mulVec_mulVec, hA_inv_left, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
  have h8w : (8 : ℤ) ∣ w ⬝ᵥ A.mulVec w := by
    rw [hw_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    obtain ⟨k, hk⟩ := quad_even_of_symm_diag_even A hsym heven (A.adjugate.mulVec u)
    exact ⟨k, by linarith⟩
  have h1 : ((w ⬝ᵥ A.mulVec w : ℤ) : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8w
  have h2 : (n : ZMod 8) = 0 := by
    rw [← Int.cast_natCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) 8).mpr (by exact_mod_cast h8n)
  rw [h1, h2]

/-! ### Index-2 even sublattice of an odd unimodular lattice -/

private noncomputable def indexTwoSublatticeMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i₀ : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  open Classical in
  Matrix.of fun i j ↦
    if j = i₀ then (if i = i₀ then 2 else 0)
    else if i = j then 1
    else if i = i₀ then (if Even (A j j) then 0 else 1)
    else 0

private lemma det_indexTwoSublatticeMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i₀ : Fin n) :
    (indexTwoSublatticeMat A i₀).det = 2 := by
  classical
  let P := indexTwoSublatticeMat A i₀
  rw [Matrix.det_apply]
  have hterm_zero : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 →
      Equiv.Perm.sign σ • ∏ i : Fin n, P (σ i) i = 0 := by
    intro σ hσ
    by_contra hne
    have hprod_ne : ∏ i : Fin n, P (σ i) i ≠ 0 := fun h0 ↦ hne (by rw [h0, smul_zero])
    have hfac : ∀ j : Fin n, P (σ j) j ≠ 0 := fun j ↦
      Finset.prod_ne_zero_iff.mp hprod_ne j (Finset.mem_univ j)
    have hσi₀ : σ i₀ = i₀ := by
      have h0 := hfac i₀
      dsimp only [P, indexTwoSublatticeMat, Matrix.of_apply] at h0
      rw [if_pos rfl] at h0
      by_contra hneq
      rw [if_neg hneq] at h0
      exact h0 rfl
    have hσ_all : ∀ j : Fin n, σ j = j := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; exact hσi₀
      · have h0 := hfac j
        dsimp only [P, indexTwoSublatticeMat, Matrix.of_apply] at h0
        rw [if_neg hj] at h0
        by_contra hneq
        rw [if_neg hneq] at h0
        by_cases hsi : σ j = i₀
        · exact hj (σ.injective (hsi.trans hσi₀.symm))
        · rw [if_neg hsi] at h0; exact h0 rfl
    exact hσ (Equiv.ext hσ_all)
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n)) (fun σ _ hσ ↦ hterm_zero σ hσ)
    (fun h ↦ (h (Finset.mem_univ 1)).elim)]
  simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
  rw [Finset.prod_eq_single i₀]
  · simp [P, indexTwoSublatticeMat]
  · intro j _ hj; simp [P, indexTwoSublatticeMat, hj]
  · intro h; exact (h (Finset.mem_univ i₀)).elim

private lemma indexTwoSublatticeMat_mulVec_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i₀ j : Fin n) [Decidable (Even (A j j))] :
    (indexTwoSublatticeMat A i₀).mulVec (Pi.single j 1) =
      if j = i₀ then (2 : ℤ) • Pi.single i₀ 1
      else Pi.single j 1 + (if Even (A j j) then (0 : ℤ) else 1) • Pi.single i₀ 1 := by
  classical
  ext i
  have hcol_ij : ((indexTwoSublatticeMat A i₀).mulVec (Pi.single j 1)) i =
      indexTwoSublatticeMat A i₀ i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol_ij]
  dsimp only [indexTwoSublatticeMat, Matrix.of_apply]
  by_cases hj : j = i₀
  · subst hj
    simp only [ite_true, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [hj, ite_false, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl, if_neg hj, mul_zero, add_zero]
    · rw [if_neg hij, if_neg hij, zero_add]
      by_cases hii₀ : i = i₀
      · subst hii₀; simp
      · rw [if_neg hii₀, if_neg hii₀, mul_zero]

/-- Every odd symmetric positive-definite unimodular integer lattice admits an index-2 even
positive-definite sublattice `B = Pᵀ * A * P` with `P.det = 2`. -/
theorem exists_index_two_even_sublattice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (hpos : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A.mulVec v)
    {i₀ : Fin n} (hi₀_odd : ¬ Even (A i₀ i₀)) :
    ∃ P : Matrix (Fin n) (Fin n) ℤ,
      P.det = 2 ∧
      (Pᵀ * A * P).IsSymm ∧
      (∀ j, Even ((Pᵀ * A * P) j j)) ∧
      (∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (Pᵀ * A * P).mulVec v) := by
  classical
  let P := indexTwoSublatticeMat A i₀
  have hP_det : P.det = 2 := det_indexTwoSublatticeMat A i₀
  have hP_det_ne : P.det ≠ 0 := by omega
  have hsym_dot : ∀ u v : Fin n → ℤ, u ⬝ᵥ A.mulVec v = v ⬝ᵥ A.mulVec u := fun u v ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hsym.eq]
  refine ⟨P, hP_det, ?_, ?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hsym.eq, Matrix.mul_assoc]
  · intro j
    have hval : (Pᵀ * A * P) j j =
        P.mulVec (Pi.single j 1) ⬝ᵥ A.mulVec (P.mulVec (Pi.single j 1)) := by
      have h1 : (Pᵀ * A * P) j j = Pi.single j 1 ⬝ᵥ (Pᵀ * A * P).mulVec (Pi.single j 1) := by
        simp [Matrix.mulVec_single]
      rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (Pi.single j 1) Pᵀ, Matrix.vecMul_transpose]
    rw [hval, indexTwoSublatticeMat_mulVec_single A i₀ j]
    by_cases hj : j = i₀
    · rw [if_pos hj, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      exact ⟨2 * (Pi.single i₀ (1 : ℤ) ⬝ᵥ A.mulVec (Pi.single i₀ 1)), by ring⟩
    · rw [if_neg hj]
      by_cases hev : Even (A j j)
      · rw [if_pos hev, zero_smul, add_zero]; simpa [Matrix.mulVec_single] using hev
      · rw [if_neg hev, one_smul, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
          dotProduct_add, hsym_dot (Pi.single i₀ 1) (Pi.single j 1)]
        have hd1 : Pi.single j (1 : ℤ) ⬝ᵥ A.mulVec (Pi.single j 1) = A j j := by
          simp [Matrix.mulVec_single]
        have hd2 : Pi.single i₀ (1 : ℤ) ⬝ᵥ A.mulVec (Pi.single i₀ 1) = A i₀ i₀ := by
          simp [Matrix.mulVec_single]
        rw [hd1, hd2]
        obtain ⟨a, ha⟩ := Int.not_even_iff_odd.mp hev
        obtain ⟨b, hb⟩ := Int.not_even_iff_odd.mp hi₀_odd
        exact ⟨a + b + 1 + (Pi.single j (1 : ℤ) ⬝ᵥ A.mulVec (Pi.single i₀ 1)), by linarith⟩
  · intro v hv
    have hPv_ne : P.mulVec v ≠ 0 := fun h0 ↦
      hv <| mulVec_injective_of_det_ne_zero hP_det_ne (by simpa [Matrix.mulVecLin_apply] using h0)
    have hval : v ⬝ᵥ (Pᵀ * A * P).mulVec v = P.mulVec v ⬝ᵥ A.mulVec (P.mulVec v) := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec v Pᵀ, Matrix.vecMul_transpose]
    rw [hval]
    exact hpos _ hPv_ne

/-- The discriminant group of an index-2 sublattice `B = Pᵀ * A * P` of a unimodular lattice
has cardinality `4`. -/
theorem odd_unimodular_discGroup_card_four {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (hdet : A.det = 1) (hP_det : P.det = 2) :
    Nat.card (DiscriminantGroup (Pᵀ * A * P)) = 4 := by
  have hBdet : (Pᵀ * A * P).det = 4 := by
    simp only [Matrix.det_mul, Matrix.det_transpose, hP_det, hdet]; norm_num
  rw [natCard_discriminantGroup _ (by omega), hBdet]
  rfl

/-! ### Explicit 4-element Gauss sum for an index-2 even sublattice -/

private lemma exp_pi_mul_I_mul_odd {k : ℤ} (hk : ¬ Even k) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ)) = -1 := by
  obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp hk
  have hperiod : Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I m
  rw [show (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) =
      (Real.pi : ℂ) * Complex.I + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, hperiod, mul_one]

private lemma odd_sublattice_two_dvd_mulVec {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (hB_even : ∀ j, Even ((Pᵀ * A * P) j j)) (w : Fin n → ℤ)
    (hw : ∀ x : Fin n → ℤ,
      ((x ⬝ᵥ A.mulVec x : ℤ) : ZMod 2) = ((w ⬝ᵥ A.mulVec x : ℤ) : ZMod 2))
    (j : Fin n) : 2 ∣ (Pᵀ.mulVec (A.mulVec w)) j := by
  have hsym_dot : ∀ u v : Fin n → ℤ, u ⬝ᵥ A.mulVec v = v ⬝ᵥ A.mulVec u := fun u v ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hsym.eq]
  have hdot : (Pᵀ.mulVec (A.mulVec w)) j = w ⬝ᵥ A.mulVec (P.mulVec (Pi.single j 1)) := by
    rw [hsym_dot]
    have h1 : (Pᵀ.mulVec (A.mulVec w)) j = Pi.single j 1 ⬝ᵥ Pᵀ.mulVec (A.mulVec w) := by simp
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hBj : P.mulVec (Pi.single j 1) ⬝ᵥ A.mulVec (P.mulVec (Pi.single j 1)) =
      (Pᵀ * A * P) j j := by
    have h1 : (Pᵀ * A * P) j j = Pi.single j 1 ⬝ᵥ (Pᵀ * A * P).mulVec (Pi.single j 1) := by
      simp [Matrix.mulVec_single]
    rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec (Pi.single j 1) Pᵀ, Matrix.vecMul_transpose]
  obtain ⟨k, hk⟩ := hB_even j
  rw [hdot]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [← hw (P.mulVec (Pi.single j 1)), hBj, hk]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [show (k : ZMod 2) + (k : ZMod 2) = 2 * (k : ZMod 2) by ring, h2, zero_mul]

private lemma odd_sublattice_dot_PT {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (hdet : A.det = 1) (hP_det : P.det = 2) (u v : Fin n → ℤ) :
    Pᵀ.mulVec u ⬝ᵥ (Pᵀ * A * P).adjugate.mulVec (Pᵀ.mulVec v) =
      4 * (u ⬝ᵥ A.adjugate.mulVec v) := by
  have hBadj : P * (Pᵀ * A * P).adjugate * Pᵀ = (4 : ℤ) • A.adjugate := by
    have h := mul_adjugate_mul_transpose_of_congr A P (by omega) (by omega)
    rw [hP_det] at h; simpa using h
  have hPT : Pᵀ.mulVec u = u ᵥ* P := by
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  calc
    Pᵀ.mulVec u ⬝ᵥ (Pᵀ * A * P).adjugate.mulVec (Pᵀ.mulVec v)
        = (u ᵥ* P) ⬝ᵥ (Pᵀ * A * P).adjugate.mulVec (Pᵀ.mulVec v) := by rw [hPT]
    _ = u ⬝ᵥ P.mulVec ((Pᵀ * A * P).adjugate.mulVec (Pᵀ.mulVec v)) :=
          (Matrix.dotProduct_mulVec u P _).symm
    _ = u ⬝ᵥ (P * (Pᵀ * A * P).adjugate * Pᵀ).mulVec v := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = u ⬝ᵥ ((4 : ℤ) • A.adjugate).mulVec v := by rw [hBadj]
    _ = 4 * (u ⬝ᵥ A.adjugate.mulVec v) := by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma odd_sublattice_char_q1_q2 {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (hdet : A.det = 1) (hP_det : P.det = 2)
    (hB_even : ∀ j, Even ((Pᵀ * A * P) j j)) {i₀ : Fin n} (hi₀_odd : ¬ Even (A i₀ i₀))
    (w : Fin n → ℤ)
    (hw : ∀ x : Fin n → ℤ,
      ((x ⬝ᵥ A.mulVec x : ℤ) : ZMod 2) = ((w ⬝ᵥ A.mulVec x : ℤ) : ZMod 2)) :
    let B := Pᵀ * A * P
    let q₁ : DiscriminantGroup B := Submodule.Quotient.mk (Pᵀ.mulVec (A.mulVec (Pi.single i₀ 1)))
    let q₂ : DiscriminantGroup B := Submodule.Quotient.mk (fun j ↦ (Pᵀ.mulVec (A.mulVec w)) j / 2)
    discChar B 0 = 1 ∧
    discChar B q₁ = -1 ∧
    discChar B q₂ = Complex.exp ((Real.pi : ℂ) * Complex.I * ((w ⬝ᵥ A.mulVec w : ℤ) : ℂ) / 4) := by
  intro B q₁ q₂
  let z₁ : Fin n → ℤ := Pᵀ.mulVec (A.mulVec (Pi.single i₀ 1))
  let z₂ : Fin n → ℤ := fun j ↦ (Pᵀ.mulVec (A.mulVec w)) j / 2
  have hB_sym : B.IsSymm := by
    rw [Matrix.IsSymm, show B = Pᵀ * A * P from rfl, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hsym.eq, Matrix.mul_assoc]
  have hB_det : B.det = 4 := by
    simp only [B, Matrix.det_mul, Matrix.det_transpose, hP_det, hdet]; norm_num
  have hB_det_ne : B.det ≠ 0 := by omega
  have hA_inv : A.adjugate * A = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
  have hz₂_two : (2 : ℤ) • z₂ = Pᵀ.mulVec (A.mulVec w) := by
    ext j; simp only [z₂, Pi.smul_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel' (odd_sublattice_two_dvd_mulVec A P hsym hB_even w hw j)
  refine ⟨discChar_zero hB_sym hB_even hB_det_ne, ?_, ?_⟩
  · rw [discChar_mk hB_sym hB_even hB_det_ne]; unfold discQuadVal
    have hq1 : z₁ ⬝ᵥ B.adjugate.mulVec z₁ = 4 * A i₀ i₀ := by
      dsimp only [z₁]
      rw [odd_sublattice_dot_PT A P hdet hP_det, Matrix.mulVec_mulVec, hA_inv, Matrix.one_mulVec]
      simp [Matrix.mulVec_single]
    rw [hq1, hB_det, show (Real.pi : ℂ) * Complex.I * ((4 * A i₀ i₀ : ℤ) : ℂ) / ((4 : ℤ) : ℂ) =
      (Real.pi : ℂ) * Complex.I * (A i₀ i₀ : ℂ) by push_cast; ring]
    exact exp_pi_mul_I_mul_odd hi₀_odd
  · rw [discChar_mk hB_sym hB_even hB_det_ne]; unfold discQuadVal
    have hq2 : z₂ ⬝ᵥ B.adjugate.mulVec z₂ = w ⬝ᵥ A.mulVec w := by
      have h4 : 4 * (z₂ ⬝ᵥ B.adjugate.mulVec z₂) = 4 * (w ⬝ᵥ A.mulVec w) := by
        calc 4 * (z₂ ⬝ᵥ B.adjugate.mulVec z₂)
            = ((2 : ℤ) • z₂) ⬝ᵥ B.adjugate.mulVec ((2 : ℤ) • z₂) := by
              rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
              ring
          _ = Pᵀ.mulVec (A.mulVec w) ⬝ᵥ B.adjugate.mulVec (Pᵀ.mulVec (A.mulVec w)) := by
              rw [hz₂_two]
          _ = 4 * (A.mulVec w ⬝ᵥ A.adjugate.mulVec (A.mulVec w)) :=
              odd_sublattice_dot_PT A P hdet hP_det _ _
          _ = 4 * (w ⬝ᵥ A.mulVec w) := by
              rw [Matrix.mulVec_mulVec, hA_inv, Matrix.one_mulVec, dotProduct_comm]
      omega
    rw [hq2, hB_det]; norm_num

private lemma odd_sublattice_bilin_q1_q2 {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (hdet : A.det = 1) (hP_det : P.det = 2)
    (hB_even : ∀ j, Even ((Pᵀ * A * P) j j)) {i₀ : Fin n} (hi₀_odd : ¬ Even (A i₀ i₀))
    (w : Fin n → ℤ)
    (hw : ∀ x : Fin n → ℤ,
      ((x ⬝ᵥ A.mulVec x : ℤ) : ZMod 2) = ((w ⬝ᵥ A.mulVec x : ℤ) : ZMod 2)) :
    let B := Pᵀ * A * P
    let q₁ : DiscriminantGroup B := Submodule.Quotient.mk (Pᵀ.mulVec (A.mulVec (Pi.single i₀ 1)))
    let q₂ : DiscriminantGroup B := Submodule.Quotient.mk (fun j ↦ (Pᵀ.mulVec (A.mulVec w)) j / 2)
    discBilin B q₁ q₂ = -1 := by
  intro B q₁ q₂
  let z₁ : Fin n → ℤ := Pᵀ.mulVec (A.mulVec (Pi.single i₀ 1))
  let z₂ : Fin n → ℤ := fun j ↦ (Pᵀ.mulVec (A.mulVec w)) j / 2
  have hB_sym : B.IsSymm := by
    rw [Matrix.IsSymm, show B = Pᵀ * A * P from rfl, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hsym.eq, Matrix.mul_assoc]
  have hB_det : B.det = 4 := by
    simp only [B, Matrix.det_mul, Matrix.det_transpose, hP_det, hdet]; norm_num
  have hB_det_ne : B.det ≠ 0 := by omega
  have hA_inv : A.adjugate * A = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
  have hz₂_two : (2 : ℤ) • z₂ = Pᵀ.mulVec (A.mulVec w) := by
    ext j; simp only [z₂, Pi.smul_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel' (odd_sublattice_two_dvd_mulVec A P hsym hB_even w hw j)
  rw [discBilin_mk hB_sym hB_det_ne]; unfold discBilinVal
  have h12 : z₁ ⬝ᵥ B.adjugate.mulVec z₂ = 2 * (w ⬝ᵥ A.mulVec (Pi.single i₀ 1)) := by
    have h2 : 2 * (z₁ ⬝ᵥ B.adjugate.mulVec z₂) = 4 * (w ⬝ᵥ A.mulVec (Pi.single i₀ 1)) := by
      calc 2 * (z₁ ⬝ᵥ B.adjugate.mulVec z₂)
          = z₁ ⬝ᵥ B.adjugate.mulVec ((2 : ℤ) • z₂) := by
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        _ = Pᵀ.mulVec (A.mulVec (Pi.single i₀ 1)) ⬝ᵥ
              B.adjugate.mulVec (Pᵀ.mulVec (A.mulVec w)) := by dsimp only [z₁]; rw [hz₂_two]
        _ = 4 * (A.mulVec (Pi.single i₀ 1) ⬝ᵥ A.adjugate.mulVec (A.mulVec w)) :=
              odd_sublattice_dot_PT A P hdet hP_det _ _
        _ = 4 * (w ⬝ᵥ A.mulVec (Pi.single i₀ 1)) := by
              rw [Matrix.mulVec_mulVec, hA_inv, Matrix.one_mulVec, dotProduct_comm]
    omega
  have hodd_w : ¬ Even (w ⬝ᵥ A.mulVec (Pi.single i₀ 1)) := fun ⟨k, hk⟩ ↦ by
    have hmod := hw (Pi.single i₀ 1)
    have hdiag : Pi.single i₀ (1 : ℤ) ⬝ᵥ A.mulVec (Pi.single i₀ 1) = A i₀ i₀ := by
      simp [Matrix.mulVec_single]
    rw [hdiag, hk] at hmod
    have hzero : ((A i₀ i₀ : ℤ) : ZMod 2) = 0 := by
      rw [hmod]; push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [show (k : ZMod 2) + (k : ZMod 2) = 2 * (k : ZMod 2) by ring, h2, zero_mul]
    exact hi₀_odd (even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hzero))
  rw [h12, hB_det, show 2 * (Real.pi : ℂ) * Complex.I *
      ((2 * (w ⬝ᵥ A.mulVec (Pi.single i₀ 1)) : ℤ) : ℂ) / ((4 : ℤ) : ℂ) =
      (Real.pi : ℂ) * Complex.I * ((w ⬝ᵥ A.mulVec (Pi.single i₀ 1) : ℤ) : ℂ) by push_cast; ring]
  exact exp_pi_mul_I_mul_odd hodd_w

private lemma odd_sublattice_q2_not_mem_perp {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (hP_det : P.det = 2)
    (hB_even : ∀ j, Even ((Pᵀ * A * P) j j)) {i₀ : Fin n} (hi₀_odd : ¬ Even (A i₀ i₀))
    (w : Fin n → ℤ)
    (hw : ∀ x : Fin n → ℤ,
      ((x ⬝ᵥ A.mulVec x : ℤ) : ZMod 2) = ((w ⬝ᵥ A.mulVec x : ℤ) : ZMod 2)) :
    let z₂ : Fin n → ℤ := fun j ↦ (Pᵀ.mulVec (A.mulVec w)) j / 2
    (Submodule.Quotient.mk z₂ : DiscriminantGroup (Pᵀ * A * P)) ∉ overlatticePerpSubgroup A P := by
  intro z₂
  rintro ⟨_, ⟨u, rfl⟩, hqu⟩
  obtain ⟨v, hv⟩ := (Submodule.Quotient.eq (discSubmodule (Pᵀ * A * P))).mp hqu.symm
  have hz2_eq : z₂ = Pᵀ.mulVec (u + (A * P).mulVec v) := by
    have h1 : z₂ = Pᵀ.mulVec u + (Pᵀ * A * P).mulVec v := eq_add_of_sub_eq' hv.symm
    rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
  have hz₂_two : (2 : ℤ) • z₂ = Pᵀ.mulVec (A.mulVec w) := by
    ext j; simp only [z₂, Pi.smul_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel' (odd_sublattice_two_dvd_mulVec A P hsym hB_even w hw j)
  have h2z2 : Pᵀ.mulVec (A.mulVec w) = Pᵀ.mulVec ((2 : ℤ) • (u + (A * P).mulVec v)) := by
    rw [← hz₂_two, hz2_eq, Matrix.mulVec_smul]
  have hP_T_det : Pᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; omega
  have hAw : A.mulVec w = (2 : ℤ) • (u + (A * P).mulVec v) :=
    mulVec_injective_of_det_ne_zero hP_T_det h2z2
  have hi0_even : Even ((A.mulVec w) i₀) := by
    rw [hAw]; simp only [Pi.smul_apply, smul_eq_mul]; exact even_two_mul _
  have hsym_dot : ∀ a b : Fin n → ℤ, a ⬝ᵥ A.mulVec b = b ⬝ᵥ A.mulVec a := fun a b ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hsym.eq]
  have hmod := hw (Pi.single i₀ 1)
  have hdiag : Pi.single i₀ (1 : ℤ) ⬝ᵥ A.mulVec (Pi.single i₀ 1) = A i₀ i₀ := by
    simp [Matrix.mulVec_single]
  have hdot : w ⬝ᵥ A.mulVec (Pi.single i₀ 1) = (A.mulVec w) i₀ := by
    rw [hsym_dot, dotProduct_comm, dotProduct_single, mul_one]
  rw [hdiag, hdot] at hmod
  obtain ⟨k, hk⟩ := hi0_even
  have hzero : ((A i₀ i₀ : ℤ) : ZMod 2) = 0 := by
    rw [hmod, hk]; push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [show (k : ZMod 2) + (k : ZMod 2) = 2 * (k : ZMod 2) by ring, h2, zero_mul]
  exact hi₀_odd (even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hzero))

/-- Explicit evaluation of the discriminant Gauss sum of an index-2 even sublattice
`B = Pᵀ * A * P` of an odd unimodular lattice `A` in terms of a characteristic vector `w`. -/
theorem odd_unimodular_gauss_sum {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (hdet : A.det = 1) (hP_det : P.det = 2)
    (hB_even : ∀ j, Even ((Pᵀ * A * P) j j)) {i₀ : Fin n} (hi₀_odd : ¬ Even (A i₀ i₀))
    (w : Fin n → ℤ)
    (hw : ∀ x : Fin n → ℤ,
      ((x ⬝ᵥ A.mulVec x : ℤ) : ZMod 2) = ((w ⬝ᵥ A.mulVec x : ℤ) : ZMod 2)) :
    ∑ᶠ x : DiscriminantGroup (Pᵀ * A * P), discChar (Pᵀ * A * P) x =
      2 * Complex.exp ((Real.pi : ℂ) * Complex.I * ((w ⬝ᵥ A.mulVec w : ℤ) : ℂ) / 4) := by
  classical
  set B := Pᵀ * A * P
  have hB_sym : B.IsSymm := by
    rw [Matrix.IsSymm, show B = Pᵀ * A * P from rfl, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hsym.eq, Matrix.mul_assoc]
  have hB_det : B.det = 4 := by
    simp only [B, Matrix.det_mul, Matrix.det_transpose, hP_det, hdet]; norm_num
  have hB_det_ne : B.det ≠ 0 := by omega
  let _ : Fintype (DiscriminantGroup B) :=
    @Fintype.ofFinite _ (finite_discriminantGroup B hB_det_ne)
  rw [finsum_eq_sum_of_fintype]
  let z₁ : Fin n → ℤ := Pᵀ.mulVec (A.mulVec (Pi.single i₀ 1))
  let z₂ : Fin n → ℤ := fun j ↦ (Pᵀ.mulVec (A.mulVec w)) j / 2
  let q₀ : DiscriminantGroup B := 0
  let q₁ : DiscriminantGroup B := Submodule.Quotient.mk z₁
  let q₂ : DiscriminantGroup B := Submodule.Quotient.mk z₂
  let q₃ : DiscriminantGroup B := q₁ + q₂
  obtain ⟨hval0', hval1', hval2'⟩ :=
    odd_sublattice_char_q1_q2 A P hsym hdet hP_det hB_even hi₀_odd w hw
  have hval0 : discChar B q₀ = 1 := hval0'
  have hval1 : discChar B q₁ = -1 := hval1'
  have hval2 : discChar B q₂ =
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((w ⬝ᵥ A.mulVec w : ℤ) : ℂ) / 4) := hval2'
  have hbil : discBilin B q₁ q₂ = -1 :=
    odd_sublattice_bilin_q1_q2 A P hsym hdet hP_det hB_even hi₀_odd w hw
  have hval3 : discChar B q₃ =
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((w ⬝ᵥ A.mulVec w : ℤ) : ℂ) / 4) := by
    rw [show q₃ = q₁ + q₂ from rfl, discChar_add hB_sym hB_even hB_det_ne, hval1, hval2, hbil]
    ring
  let Hp := overlatticePerpSubgroup A P
  have hq0_in : q₀ ∈ Hp := Hp.zero_mem
  have hq1_in : q₁ ∈ Hp := ⟨z₁, ⟨A.mulVec (Pi.single i₀ 1), rfl⟩, rfl⟩
  have hq2_notin : q₂ ∉ Hp := odd_sublattice_q2_not_mem_perp A P hsym hP_det hB_even hi₀_odd w hw
  have hq3_notin : q₃ ∉ Hp := fun h3 ↦ hq2_notin <| by
    have := Hp.sub_mem h3 hq1_in; rwa [add_sub_cancel_left] at this
  have h01 : q₀ ≠ q₁ := fun h ↦ by
    have hv := congrArg (discChar B) h; rw [hval0, hval1] at hv; norm_num at hv
  have h02 : q₀ ≠ q₂ := fun h ↦ hq2_notin (h ▸ hq0_in)
  have h03 : q₀ ≠ q₃ := fun h ↦ hq3_notin (h ▸ hq0_in)
  have h12 : q₁ ≠ q₂ := fun h ↦ hq2_notin (h ▸ hq1_in)
  have h13 : q₁ ≠ q₃ := fun h ↦ hq3_notin (h ▸ hq1_in)
  have h23 : q₂ ≠ q₃ := fun h ↦ h01 <| (add_right_cancel (b := q₂)
    (by simpa [q₃] using h.symm : q₁ + q₂ = 0 + q₂)).symm
  let S4 : Finset (DiscriminantGroup B) := {q₀, q₁, q₂, q₃}
  have hcard4 : Fintype.card (DiscriminantGroup B) = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact odd_unimodular_discGroup_card_four A P hdet hP_det
  have hS4_univ : S4 = Finset.univ :=
    Finset.eq_univ_of_card S4 (by simp [S4, h01, h02, h03, h12, h13, h23, hcard4])
  rw [← hS4_univ]
  simp only [S4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h03,
    h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton, hval0, hval1, hval2, hval3]
  ring

/-! ### van der Blij's theorem -/

/-- **van der Blij's theorem for positive-definite unimodular integer lattices.**
If `A : Matrix (Fin n) (Fin n) ℤ` is symmetric, positive-definite, and unimodular (`A.det = 1`),
and `w : Fin n → ℤ` is a characteristic vector (`∀ x, xᵀ A x ≡ wᵀ A x (mod 2)`), then
`((w ⬝ᵥ A.mulVec w : ℤ) : ZMod 8) = (n : ZMod 8)`. -/
theorem van_der_blij_posdef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (hpos : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A.mulVec v)
    (hdet : A.det = 1) (w : Fin n → ℤ)
    (hw : ∀ x : Fin n → ℤ,
      ((x ⬝ᵥ A.mulVec x : ℤ) : ZMod 2) = ((w ⬝ᵥ A.mulVec x : ℤ) : ZMod 2)) :
    ((w ⬝ᵥ A.mulVec w : ℤ) : ZMod 8) = (n : ZMod 8) := by
  by_cases heven : ∀ i : Fin n, Even (A i i)
  · exact van_der_blij_of_even A hsym heven hpos hdet w hw
  · push Not at heven
    obtain ⟨i₀, hi₀_odd⟩ := heven
    obtain ⟨P, hP_det, hB_sym, hB_even, hB_pos⟩ :=
      exists_index_two_even_sublattice A hsym hpos hi₀_odd
    set B := Pᵀ * A * P
    have hB_det : B.det = 4 := by
      simp only [B, Matrix.det_mul, Matrix.det_transpose, hP_det, hdet]; norm_num
    have hsum_B := odd_unimodular_gauss_sum A P hsym hdet hP_det hB_even hi₀_odd w hw
    have hm := milgram_even_posdef B hB_sym hB_even hB_pos
    rw [hsum_B, hB_det] at hm
    have hsqrt4 : Real.sqrt ((4 : ℤ) : ℝ) = 2 := by
      rw [show ((4 : ℤ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hsqrt4] at hm
    push_cast at hm
    have hexp_eq :
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((w ⬝ᵥ A.mulVec w : ℤ) : ℂ) / 4) =
          Complex.exp ((n : ℂ) * Real.pi * Complex.I / 4) :=
      mul_left_cancel₀ two_ne_zero hm
    have hexp_diff :
        Complex.exp (((w ⬝ᵥ A.mulVec w - (n : ℤ) : ℤ) : ℂ) * Real.pi * Complex.I / 4) = 1 := by
      rw [show (((w ⬝ᵥ A.mulVec w - (n : ℤ) : ℤ) : ℂ) * Real.pi * Complex.I / 4) =
          ((Real.pi : ℂ) * Complex.I * ((w ⬝ᵥ A.mulVec w : ℤ) : ℂ) / 4) -
            ((n : ℂ) * Real.pi * Complex.I / 4) by push_cast; ring,
        Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
    have hdiff0 : ((w ⬝ᵥ A.mulVec w - (n : ℤ) : ℤ) : ZMod 8) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr
        (eight_dvd_of_exp_pi_mul_I_div_four_eq_one hexp_diff)
    push_cast at hdiff0
    exact sub_eq_zero.mp hdiff0

/-- `Matrix.PosDef` form of van der Blij's theorem. -/
theorem van_der_blij_of_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (hdet : A.det = 1) (w : Fin n → ℤ)
    (hw : ∀ x : Fin n → ℤ,
      ((x ⬝ᵥ A.mulVec x : ℤ) : ZMod 2) = ((w ⬝ᵥ A.mulVec x : ℤ) : ZMod 2)) :
    ((w ⬝ᵥ A.mulVec w : ℤ) : ZMod 8) = (n : ZMod 8) := by
  obtain ⟨hsym, hpos⟩ := isSymm_and_pos_of_posDef A hpd
  exact van_der_blij_posdef A hsym hpos hdet w hw

end Matrix
