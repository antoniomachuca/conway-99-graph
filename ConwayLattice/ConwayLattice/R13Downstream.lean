/-
  ConwayLattice/R13Downstream.lean

  M9: Complete downstream bridge from `ConwayLattice.R13Bridge` (M8) to `Matrix99.Z2D1Reduction`
  directly on `Matrix99.Z2Quotient.QuotientSystem Q S`, covering Note 80 §2.3–2.4 in full:

  1. `r13_leg_pivot_qr7` (`R13+Leg`, `ε₀ = ε₁ = +1`): every mod-7-nonsingular `13 × 13` principal
     pivot `M_P` satisfies `chi7 ((M_P.map Int.cast).det) = 1`.
  2. `schurEntry_dvd_seven` and `leg49_schur_det_qr7` (`Leg49` at `r = 13`): every `2 × 2`
     principal minor of `J49` lies in `{0, 1, 2, 4} (mod 7)`.
  3. Exact 2D anisotropic factorization `exists_anisotropic_gram2_factorization`:
     `4 * M_P.det * J49 S P x y = ξ x ⬝ᵥ Q₂ *ᵥ ξ y` with `chi7 Q₂.det = 1`, yielding:
     - Unconditional `Val7_Odd` for diagonal entries (`r13_schur_val7_odd_diag_mod343`),
       arbitrary/degenerate pairs (`r13_schur_val7_odd_pair_mod343`), arbitrary integer linear
       combinations (`r13_schur_val7_odd_linear_mod343`), and all even powers `7^(2k) → 7^(2k+1)`
       (`r13_schur_val7_odd_pow`) — without any `det ≠ 0` side condition.
     - `Rank2_49` (`r13_rank2_49_minor3_zero_int`, `r13_rank2_49_minor3_zero_mod7`,
       `r13_rank2_49_minor3_emod7`, `r13_rank2_49_finrank_le_two`): every `3 × 3` minor of `J49`
       vanishes (over `ℤ` and `ZMod 7`), and `rankMod7 (Matrix.of (J49 S P)) ≤ 2`.
  4. Rank-12 pivot setting & `O(49)` invariance (Note 80 §2.3 Case `r = 12`):
     - `r12_forces_global_rank13` and `r12_exists_pivot13_extension`
     - `r12_schur_sylvester_identity` and `r12_border_dvd_seven`
     - `r12_schur_mod49_invariance` (bridging to `Z2D1Reduction.mod49_invariance_step`)
     - `r12_leg49_schur_det_qr7`, `r12_rank2_49_minor3_zero_mod7`, `r12_rank2_49_minor3_emod7`
     - `r12_submatrix_schurEntry12_dvd_seven`, `r12_submatrix_leg49`, `r12_submatrix_rank2_49`.

  Status: PROVED (classical), axioms `[propext, Classical.choice, Quot.sound]`.
  Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`.
-/

import ConwayLattice.R13Bridge
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace ConwayLattice
namespace R13Downstream

open Finset Matrix ConwayLattice.R13Bridge ConwayLattice.R13Oddity ConwayLattice.R13QuadSumF7
open ConwayLattice.Order2Frame (Mp_sys)
open Matrix99.Z2Quotient (QuotientSystem)
open Matrix99.Z2D1Reduction (leg49_minor_qr7 anisotropic_qr7 val7_odd_mod343 mod7n)

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma det_map_hom {α R S : Type*} [Fintype α] [DecidableEq α] [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix α α R) : (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

private lemma det_map_intCast {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) : (M.map (Int.cast : ℤ → ZMod 7)).det = (M.det : ZMod 7) := by
  have h1 := det_map_hom (Int.castRingHom (ZMod 7)) M
  have h2 : M.map (Int.castRingHom (ZMod 7)) = M.map (Int.cast : ℤ → ZMod 7) := by ext i j; rfl
  rw [h2] at h1
  exact h1

private lemma adjugate_map_hom {α R S : Type*} [Fintype α] [DecidableEq α] [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix α α R) : (M.map f).adjugate = M.adjugate.map f :=
  (RingHom.map_adjugate f M).symm

private lemma map_int_smul {α β R : Type*} [CommRing R] (c : ℤ) (M : Matrix α β ℤ) :
    (c • M).map (Int.castRingHom R) = (c : R) • M.map (Int.castRingHom R) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_mul]

private lemma map_hom_sub {α β R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M N : Matrix α β R) : (M - N).map f = M.map f - N.map f := by
  ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]

private lemma map_hom_add {α β R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M N : Matrix α β R) : (M + N).map f = M.map f + N.map f := by
  ext i j; simp only [Matrix.map_apply, Matrix.add_apply, map_add]

private lemma map_hom_zero {α β R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : (0 : Matrix α β R).map f = 0 := by
  ext i j; simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]

private lemma map_hom_one {α R S : Type*} [DecidableEq α] [CommRing R] [CommRing S]
    (f : R →+* S) : (1 : Matrix α α R).map f = 1 := by
  ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

private lemma det_fromBlocks_nonsing {m n K : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Field K]
    (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K) (D : Matrix n n K)
    (hA : A.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-- Polymorphic cleared-denominator Schur determinant for a `2 × 2` bottom-right block over `ℤ`.
Keeping `m` abstract ensures Lean's kernel never unfolds `Matrix.det` on concrete `Fin m`. -/
private lemma det_fromBlocks_fin2_int {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℤ) (B : Matrix m (Fin 2) ℤ)
    (C : Matrix (Fin 2) m ℤ) (D : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det ≠ 0) :
    A.det * (Matrix.fromBlocks A B C D).det = (A.det • D - C * A.adjugate * B).det := by
  let fQ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hAQ_ne : (A.map fQ).det ≠ 0 := by
    rw [det_map_hom]; exact Int.cast_ne_zero.mpr hA
  have hblk : (Matrix.fromBlocks A B C D).map fQ =
      Matrix.fromBlocks (A.map fQ) (B.map fQ) (C.map fQ) (D.map fQ) := by
    ext x y; cases x <;> cases y <;> simp
  have hschur : ((Matrix.fromBlocks A B C D).map fQ).det =
      (A.map fQ).det * (D.map fQ - C.map fQ * (A.map fQ)⁻¹ * B.map fQ).det := by
    rw [hblk]
    exact det_fromBlocks_nonsing (A.map fQ) (B.map fQ) (C.map fQ) (D.map fQ) hAQ_ne
  have hinvQ : (A.map fQ)⁻¹ = ((A.det : ℚ)⁻¹) • (A.adjugate.map fQ) := by
    rw [Matrix.inv_def, det_map_hom, Ring.inverse_eq_inv', adjugate_map_hom]; rfl
  have hS : (A.det : ℚ) • (D.map fQ - C.map fQ * (A.map fQ)⁻¹ * B.map fQ) =
      (A.det • D - C * A.adjugate * B).map fQ := by
    rw [map_hom_sub, map_int_smul, Matrix.map_mul, Matrix.map_mul, hinvQ]
    have hAd_ne : (A.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA
    have hc : (A.det : ℚ) * (A.det : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hAd_ne
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul]
    calc
      (A.det : ℚ) * (D.map fQ i j - (A.det : ℚ)⁻¹ * (C.map fQ * A.adjugate.map fQ * B.map fQ) i j)
          = (A.det : ℚ) * D.map fQ i j - ((A.det : ℚ) * (A.det : ℚ)⁻¹) *
              (C.map fQ * A.adjugate.map fQ * B.map fQ) i j := by ring
      _ = (A.det : ℚ) * D.map fQ i j - (C.map fQ * A.adjugate.map fQ * B.map fQ) i j := by
            rw [hc, one_mul]
  have hdetS := congrArg Matrix.det hS
  rw [Matrix.det_smul, Fintype.card_fin] at hdetS
  have hmul : (A.det : ℚ) * ((Matrix.fromBlocks A B C D).map fQ).det =
      ((A.det • D - C * A.adjugate * B).map fQ).det := by
    rw [hschur, det_map_hom]
    change (A.det : ℚ) * ((A.det : ℚ) * _) = _
    rw [← mul_assoc, ← sq, hdetS]
  rw [det_map_hom, det_map_hom] at hmul
  have hQ : ((A.det * (Matrix.fromBlocks A B C D).det : ℤ) : ℚ) =
      (((A.det • D - C * A.adjugate * B).det : ℤ) : ℚ) := by
    simpa [fQ] using hmul
  exact Int.cast_injective hQ

/-- Polymorphic cleared-denominator Schur identity for a `1 × 1` bottom-right block over a field. -/
private lemma det_fromBlocks_fin1_field {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (A : Matrix m m K) (B : Matrix m (Fin 1) K)
    (C : Matrix (Fin 1) m K) (D : Matrix (Fin 1) (Fin 1) K)
    (hA : A.det ≠ 0) (hdet : (Matrix.fromBlocks A B C D).det = 0) :
    A.det * D 0 0 - (C * A.adjugate * B) 0 0 = 0 := by
  have hschur := det_fromBlocks_nonsing A B C D hA
  rw [hdet] at hschur
  have h1x1 : (D - C * A⁻¹ * B).det = 0 := (mul_eq_zero.mp hschur.symm).resolve_left hA
  rw [Matrix.det_fin_one] at h1x1
  have hinv : A⁻¹ = A.det⁻¹ • A.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv] at h1x1
  have hmul := congrArg (A.det * ·) h1x1
  rw [mul_zero] at hmul
  simp only [Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    mul_sub] at hmul
  have hc : A.det * A.det⁻¹ = 1 := mul_inv_cancel₀ hA
  rw [← mul_assoc, hc, one_mul] at hmul
  exact hmul

private lemma submatrix_eq_E_mul {α β R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) (f : β → α) :
    M.submatrix f f =
      (Matrix.of fun a b => if a = f b then (1 : R) else 0)ᵀ * M *
        (Matrix.of fun a b => if a = f b then (1 : R) else 0) := by
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y)]
  · simp [Finset.sum_ite_eq']
  · intro z _ hz; simp [hz]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-! ## Section 1. Unimodular-to-discriminant Legendre equality (`ε₀ = ε₁ = +1`) -/

section EpsilonEquality

/-- Over `ZMod 7`, if `diag d` has `F₇`-rank `r`, then `d` has exactly `r` nonzero entries;
hence there exists a permutation moving the `r` nonzero entries to `Fin r` and the rest to
`Fin (n - r)`. -/
private lemma exists_perm_diagonal_nonzero {n r : ℕ} (d : Fin n → ZMod 7)
    (hr : Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (Matrix.diagonal d))) = r) :
    ∃ (e : Fin r ⊕ Fin (n - r) ≃ Fin n),
      (∀ i : Fin r, d (e (Sum.inl i)) ≠ 0) ∧
      (∀ j : Fin (n - r), d (e (Sum.inr j)) = 0) := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i => d i ≠ 0)
  have hrange : LinearMap.range (Matrix.mulVecLin (Matrix.diagonal d)) =
      Submodule.pi Set.univ (fun i => if i ∈ s then (⊤ : Submodule (ZMod 7) (ZMod 7)) else ⊥) := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_pi, Set.mem_univ,
      forall_true_left, s, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩ i
      by_cases hdi : d i = 0
      · rw [if_neg (not_not.mpr hdi), Submodule.mem_bot, Matrix.mulVec_diagonal, hdi, zero_mul]
      · rw [if_pos hdi]; trivial
    · intro hy
      refine ⟨fun i => if d i = 0 then 0 else (d i)⁻¹ * y i, ?_⟩
      ext i
      rw [Matrix.mulVec_diagonal]
      by_cases hdi : d i = 0
      · have h0 := hy i
        rw [if_neg (not_not.mpr hdi), Submodule.mem_bot] at h0
        simp [hdi, h0]
      · simp [hdi]
  -- Cardinality of `s` equals `r`.
  have hscard : s.card = r := by
    let φ : LinearMap.range (Matrix.mulVecLin (Matrix.diagonal d)) ≃ₗ[ZMod 7] (s → ZMod 7) :=
      { toFun := fun y i => y.1 i.1
        invFun := fun f =>
          ⟨fun i => if hi : i ∈ s then f ⟨i, hi⟩ else 0, by
            rw [hrange]
            intro i _
            dsimp only
            by_cases hi : i ∈ s
            · rw [if_pos hi]; trivial
            · rw [if_neg hi, dif_neg hi]; rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun y => by
          apply Subtype.ext
          ext i
          by_cases hi : i ∈ s
          · simp [hi]
          · have hmem : y.1 ∈ Submodule.pi Set.univ
                (fun i => if i ∈ s then (⊤ : Submodule (ZMod 7) (ZMod 7)) else ⊥) :=
              hrange ▸ y.2
            have h0 := hmem i (Set.mem_univ i)
            dsimp only at h0
            have h0' : y.1 i = 0 := by
              rw [if_neg hi] at h0
              exact (Submodule.mem_bot (ZMod 7)).mp h0
            simp [hi, h0']
        right_inv := fun f => by ext i; simp [i.2] }
    have hfr := φ.finrank_eq
    rw [hr, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfr
    exact hfr.symm
  have hle : r ≤ n := by
    rw [← hscard]
    exact (Finset.card_le_univ s).trans (by simp)
  have hsc_card : sᶜ.card = n - r := by
    rw [Finset.card_compl, Fintype.card_fin, hscard]
  let e1 : Fin r ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hscard])).symm
  let e2 : Fin (n - r) ≃ (sᶜ : Finset (Fin n)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsc_card])).symm
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    (Equiv.sumCongr e1 e2).trans
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i => if hi : i ∈ s then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
        left_inv := fun x => by
          cases x with
          | inl a => simp [a.2]
          | inr b =>
            have hb : b.1 ∉ s := Finset.mem_compl.mp b.2
            simp [hb]
        right_inv := fun i => by
          by_cases hi : i ∈ s <;> simp [hi] }
  refine ⟨e, ?_, ?_⟩
  · intro i
    have hmem : (e1 i).1 ∈ s := (e1 i).2
    exact (Finset.mem_filter.mp hmem).2
  · intro j
    have hmem : (e2 j).1 ∈ sᶜ := (e2 j).2
    have hnot : (e2 j).1 ∉ s := Finset.mem_compl.mp hmem
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    exact hnot

/-- Polymorphic dual-block Legendre equality (`chi7 J₁.det = chi7 D₂₂_7.det`) over abstract
finite index types `n` and `m`. Keeping `n` and `m` abstract guarantees Lean's kernel never
unfolds `Matrix.det` or `Matrix.adjugate` on concrete `Fin 20` / `Fin 22`. -/
private lemma dual_block_product_mod7
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A B : Matrix n n ℤ) (hAB : A * B = (7 : ℤ) • 1) (hAdet : A.det = 49)
    (e : m ⊕ Fin 2 ≃ n) (U_sq : Matrix n n ℤ)
    (J₁ : Matrix m m (ZMod 7)) (hJ₁_det : J₁.det ≠ 0)
    (hP_det : (U_sq.det : ZMod 7) ≠ 0)
    (hC_mod7 : ((U_sq.submatrix id e)ᵀ * A * (U_sq.submatrix id e)).map (Int.cast : ℤ → ZMod 7) =
      Matrix.fromBlocks J₁ 0 0 0) :
    ∃ V : Matrix (m ⊕ Fin 2) n ℤ,
      let D₂₂_7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
        (V * B * Vᵀ).toBlocks₂₂.map (Int.cast : ℤ → ZMod 7)
      D₂₂_7.det ≠ 0 ∧ chi7 J₁.det = chi7 D₂₂_7.det := by
  let V : Matrix (m ⊕ Fin 2) n ℤ := U_sq.adjugate.submatrix e id
  refine ⟨V, ?_⟩
  intro D₂₂_7
  let U : Matrix n (m ⊕ Fin 2) ℤ := U_sq.submatrix id e
  let C : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) ℤ := Uᵀ * A * U
  let C₁₁ : Matrix m m ℤ := C.toBlocks₁₁
  let C₁₂ : Matrix m (Fin 2) ℤ := C.toBlocks₁₂
  let C₂₁ : Matrix (Fin 2) m ℤ := C.toBlocks₂₁
  let C₂₂ : Matrix (Fin 2) (Fin 2) ℤ := C.toBlocks₂₂
  have hC_blocks : C = Matrix.fromBlocks C₁₁ C₁₂ C₂₁ C₂₂ := (Matrix.fromBlocks_toBlocks C).symm
  have hC₁₁_mod7 : C₁₁.map (Int.cast : ℤ → ZMod 7) = J₁ := by
    ext i j
    have h1 := congrFun (congrFun hC_mod7 (Sum.inl i)) (Sum.inl j)
    simpa [C₁₁, C, U, Matrix.toBlocks₁₁] using h1
  have hC₁₂_dvd : ∀ i j, (7 : ℤ) ∣ C₁₂ i j := fun i j => by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    have h1 := congrFun (congrFun hC_mod7 (Sum.inl i)) (Sum.inr j)
    simpa [C₁₂, C, U, Matrix.toBlocks₁₂] using h1
  have hC₂₁_dvd : ∀ i j, (7 : ℤ) ∣ C₂₁ i j := fun i j => by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    have h1 := congrFun (congrFun hC_mod7 (Sum.inr i)) (Sum.inl j)
    simpa [C₂₁, C, U, Matrix.toBlocks₂₁] using h1
  have hC₂₂_dvd : ∀ i j, (7 : ℤ) ∣ C₂₂ i j := fun i j => by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    have h1 := congrFun (congrFun hC_mod7 (Sum.inr i)) (Sum.inr j)
    simpa [C₂₂, C, U, Matrix.toBlocks₂₂] using h1
  let H₁₂ : Matrix m (Fin 2) ℤ := Matrix.of fun i j => C₁₂ i j / 7
  let H₂₁ : Matrix (Fin 2) m ℤ := Matrix.of fun i j => C₂₁ i j / 7
  let H₂₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => C₂₂ i j / 7
  have hC₁₂_eq : C₁₂ = (7 : ℤ) • H₁₂ := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, H₁₂, Matrix.of_apply]
    exact (Int.mul_ediv_cancel' (hC₁₂_dvd i j)).symm
  have hC₂₁_eq : C₂₁ = (7 : ℤ) • H₂₁ := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, H₂₁, Matrix.of_apply]
    exact (Int.mul_ediv_cancel' (hC₂₁_dvd i j)).symm
  have hC₂₂_eq : C₂₂ = (7 : ℤ) • H₂₂ := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, H₂₂, Matrix.of_apply]
    exact (Int.mul_ediv_cancel' (hC₂₂_dvd i j)).symm
  have hC₁₁_det_mod7 : (C₁₁.det : ZMod 7) = J₁.det := by
    rw [← det_map_intCast C₁₁, hC₁₁_mod7]
  have hC₁₁_det_ne : C₁₁.det ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero] at hC₁₁_det_mod7; exact hJ₁_det hC₁₁_det_mod7.symm
  have hC_det : C.det = U_sq.det ^ 2 * 49 := by
    have hC_sub : C = (U_sqᵀ * A * U_sq).submatrix e e := by
      ext x y
      simp only [C, U, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
    rw [hC_sub, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hAdet]
    ring
  have hdet_schur_int :
      C₁₁.det * U_sq.det ^ 2 =
        (C₁₁.det • H₂₂ - (7 : ℤ) • (H₂₁ * C₁₁.adjugate * H₁₂)).det := by
    have hschur := det_fromBlocks_fin2_int C₁₁ C₁₂ C₂₁ C₂₂ hC₁₁_det_ne
    rw [← hC_blocks, hC_det, hC₁₂_eq, hC₂₁_eq, hC₂₂_eq] at hschur
    have hfac : C₁₁.det • ((7 : ℤ) • H₂₂) - ((7 : ℤ) • H₂₁) * C₁₁.adjugate * ((7 : ℤ) • H₁₂) =
        (7 : ℤ) • (C₁₁.det • H₂₂ - (7 : ℤ) • (H₂₁ * C₁₁.adjugate * H₁₂)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul]
      ring
    rw [hfac, Matrix.det_smul, Fintype.card_fin] at hschur
    apply mul_left_cancel₀ (by decide : (49 : ℤ) ≠ 0)
    calc
      49 * (C₁₁.det * U_sq.det ^ 2) = C₁₁.det * (U_sq.det ^ 2 * 49) := by ring
      _ = 7 ^ 2 * (C₁₁.det • H₂₂ - (7 : ℤ) • (H₂₁ * C₁₁.adjugate * H₁₂)).det := hschur
      _ = 49 * (C₁₁.det • H₂₂ - (7 : ℤ) • (H₂₁ * C₁₁.adjugate * H₁₂)).det := by ring
  let H₂₂_7 : Matrix (Fin 2) (Fin 2) (ZMod 7) := H₂₂.map (Int.cast : ℤ → ZMod 7)
  have hJ₁_H₂₂ : (U_sq.det : ZMod 7) ^ 2 = J₁.det * H₂₂_7.det := by
    have hmod := congrArg (Int.cast : ℤ → ZMod 7) hdet_schur_int
    have hmap_inner : ((C₁₁.det • H₂₂ - (7 : ℤ) • (H₂₁ * C₁₁.adjugate * H₁₂)).map
        (Int.castRingHom (ZMod 7))) = (C₁₁.det : ZMod 7) • H₂₂_7 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Int.coe_castRingHom, Int.cast_sub, Int.cast_mul, H₂₂_7]
      have h7 : ((7 : ℤ) : ZMod 7) = 0 := by decide
      rw [h7, zero_mul, sub_zero]
    have hdet_inner : (((C₁₁.det • H₂₂ - (7 : ℤ) • (H₂₁ * C₁₁.adjugate * H₁₂)).det : ℤ) : ZMod 7) =
        J₁.det ^ 2 * H₂₂_7.det := by
      have h1 := det_map_hom (Int.castRingHom (ZMod 7))
        (C₁₁.det • H₂₂ - (7 : ℤ) • (H₂₁ * C₁₁.adjugate * H₁₂))
      rw [hmap_inner, Matrix.det_smul, Fintype.card_fin, hC₁₁_det_mod7] at h1
      exact h1.symm
    simp only [Int.cast_mul, Int.cast_pow] at hmod
    rw [hC₁₁_det_mod7, hdet_inner] at hmod
    apply mul_left_cancel₀ hJ₁_det
    linear_combination hmod
  -- Dual matrix `D = V * B * Vᵀ`.
  have hUV : U * V = U_sq.det • (1 : Matrix n n ℤ) := by
    ext i j
    simp only [U, V, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp e (fun k => U_sq i k * U_sq.adjugate k j)]
    have h1 := congrFun (congrFun (Matrix.mul_adjugate U_sq) i) j
    simpa [Matrix.mul_apply] using h1
  have hVU : V * U = U_sq.det • (1 : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) ℤ) := by
    ext i j
    simp only [U, V, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    have h1 := congrFun (congrFun (Matrix.adjugate_mul U_sq) (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1 ⊢
    rw [h1]; simp
  let D : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) ℤ := V * B * Vᵀ
  have hCD : C * D = (7 * U_sq.det ^ 2) • (1 : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) ℤ) := by
    calc
      C * D = Uᵀ * (A * ((U * V) * (B * Vᵀ))) := by
        simp only [C, D, Matrix.mul_assoc]
      _ = Uᵀ * (A * ((U_sq.det • (1 : Matrix n n ℤ)) * (B * Vᵀ))) := by
        rw [hUV]
      _ = U_sq.det • (Uᵀ * ((A * B) * Vᵀ)) := by
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = U_sq.det • (Uᵀ * (((7 : ℤ) • (1 : Matrix n n ℤ)) * Vᵀ)) := by
        rw [hAB]
      _ = (7 * U_sq.det) • (V * U)ᵀ := by
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul, mul_comm U_sq.det 7,
          Matrix.transpose_mul]
      _ = (7 * U_sq.det) • (U_sq.det • (1 : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) ℤ))ᵀ := by
        rw [hVU]
      _ = (7 * U_sq.det ^ 2) • (1 : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) ℤ) := by
        rw [Matrix.transpose_smul, Matrix.transpose_one, smul_smul]
        exact congrArg (· • (1 : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) ℤ)) (by ring)
  let D₁₂ : Matrix m (Fin 2) ℤ := D.toBlocks₁₂
  let D₂₂ : Matrix (Fin 2) (Fin 2) ℤ := D.toBlocks₂₂
  have hD_blocks : D = Matrix.fromBlocks D.toBlocks₁₁ D₁₂ D.toBlocks₂₁ D₂₂ :=
    (Matrix.fromBlocks_toBlocks D).symm
  have hCD_blocks :
      Matrix.fromBlocks C₁₁ C₁₂ C₂₁ C₂₂ * Matrix.fromBlocks D.toBlocks₁₁ D₁₂ D.toBlocks₂₁ D₂₂ =
        Matrix.fromBlocks ((7 * U_sq.det ^ 2) • (1 : Matrix m m ℤ)) 0 0
          ((7 * U_sq.det ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [← hC_blocks, ← hD_blocks, hCD, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      smul_zero, smul_zero]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hCD_blocks
  have hD₁₂_mod7 : D₁₂.map (Int.cast : ℤ → ZMod 7) = 0 := by
    have htr := hCD_blocks.2.1
    rw [hC₁₂_eq] at htr
    have hmod : J₁ * D₁₂.map (Int.cast : ℤ → ZMod 7) = 0 := by
      have h1 := congrArg (fun M => M.map (Int.castRingHom (ZMod 7))) htr
      rw [map_hom_add, Matrix.map_mul, Matrix.map_mul, map_int_smul, map_hom_zero] at h1
      have h7 : ((7 : ℤ) : ZMod 7) = 0 := by decide
      simp only [Int.coe_castRingHom, h7, zero_smul, Matrix.zero_mul, add_zero] at h1
      change C₁₁.map (Int.cast : ℤ → ZMod 7) * D₁₂.map (Int.cast : ℤ → ZMod 7) = 0 at h1
      rwa [hC₁₁_mod7] at h1
    have hJ₁_unit : IsUnit J₁.det := isUnit_iff_ne_zero.mpr hJ₁_det
    calc
      D₁₂.map (Int.cast : ℤ → ZMod 7) = (J₁⁻¹ * J₁) * D₁₂.map (Int.cast : ℤ → ZMod 7) := by
        rw [Matrix.nonsing_inv_mul J₁ hJ₁_unit, Matrix.one_mul]
      _ = J₁⁻¹ * (J₁ * D₁₂.map (Int.cast : ℤ → ZMod 7)) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hmod, Matrix.mul_zero]
  have hH₂₂_D₂₂ : H₂₂_7 * D₂₂_7 = ((U_sq.det : ZMod 7) ^ 2) • 1 := by
    have hbr := hCD_blocks.2.2.2
    rw [hC₂₁_eq, hC₂₂_eq, Matrix.smul_mul, Matrix.smul_mul, ← smul_add] at hbr
    have hdiv7 : H₂₁ * D₁₂ + H₂₂ * D₂₂ = (U_sq.det ^ 2) • 1 := by
      ext i j
      have hij := congrFun (congrFun hbr i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij ⊢
      rw [mul_assoc] at hij
      exact mul_left_cancel₀ (by decide : (7 : ℤ) ≠ 0) hij
    have h1 := congrArg (fun M => M.map (Int.castRingHom (ZMod 7))) hdiv7
    rw [map_hom_add, Matrix.map_mul, Matrix.map_mul, map_int_smul, map_hom_one] at h1
    change H₂₁.map (Int.cast : ℤ → ZMod 7) * D₁₂.map (Int.cast : ℤ → ZMod 7) +
      H₂₂_7 * D₂₂_7 = ((U_sq.det ^ 2 : ℤ) : ZMod 7) • 1 at h1
    rw [hD₁₂_mod7, Matrix.mul_zero, zero_add, Int.cast_pow] at h1
    exact h1
  have hdet_HD : H₂₂_7.det * D₂₂_7.det = ((U_sq.det : ZMod 7) ^ 2) ^ 2 := by
    have h1 := congrArg Matrix.det hH₂₂_D₂₂
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h1
    exact h1
  have hD₂₂_det_ne : D₂₂_7.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_HD
    exact pow_ne_zero 2 (pow_ne_zero 2 hP_det) hdet_HD.symm
  have hchi_HD : chi7 H₂₂_7.det * chi7 D₂₂_7.det = 1 := by
    have h1 := congrArg chi7 hdet_HD
    rw [chi7_mul, sq ((U_sq.det : ZMod 7) ^ 2),
      chi7_sq_of_ne_zero ((U_sq.det : ZMod 7) ^ 2) (pow_ne_zero 2 hP_det)] at h1
    exact h1
  have hchi_JH : chi7 J₁.det * chi7 H₂₂_7.det = 1 := by
    have h1 := congrArg chi7 hJ₁_H₂₂
    rw [chi7_mul, sq (U_sq.det : ZMod 7),
      chi7_sq_of_ne_zero (U_sq.det : ZMod 7) hP_det] at h1
    exact h1.symm
  refine ⟨hD₂₂_det_ne, ?_⟩
  calc
    chi7 J₁.det
        = chi7 J₁.det * (chi7 H₂₂_7.det * chi7 D₂₂_7.det) := by
            rw [hchi_HD, mul_one]
    _ = (chi7 J₁.det * chi7 H₂₂_7.det) * chi7 D₂₂_7.det := by
            ring
    _ = chi7 D₂₂_7.det := by rw [hchi_JH, one_mul]

/-- Polymorphic Step 1 of `exists_unimodular_block_qr7`: block-diagonalize any mod-7-symmetric
integer matrix `A` of `F₇`-rank `r` into `fromBlocks J₁ 0 0 0` and lift the change-of-basis matrix
to `U_sq : Matrix (Fin n) (Fin n) ℤ`. Keeping `n` and `r` abstract ensures Lean's kernel never
unfolds `Matrix.det` or `Matrix.inv` on concrete `Fin 22` / `Fin 20`. -/
private lemma exists_block_diag_lift {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hA7_symm : (A.map (Int.cast : ℤ → ZMod 7)).IsSymm)
    (hrank_A7 : Module.finrank (ZMod 7)
      (LinearMap.range (Matrix.mulVecLin (A.map (Int.cast : ℤ → ZMod 7)))) = r) :
    ∃ (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
      (U7 : Matrix (Fin n) (Fin r ⊕ Fin (n - r)) (ZMod 7))
      (U7inv : Matrix (Fin r ⊕ Fin (n - r)) (Fin n) (ZMod 7))
      (J₁ : Matrix (Fin r) (Fin r) (ZMod 7))
      (U_sq : Matrix (Fin n) (Fin n) ℤ),
      U7 * U7inv = 1 ∧ U7inv * U7 = 1 ∧
      J₁.IsSymm ∧ J₁.det ≠ 0 ∧
      U7ᵀ * A.map (Int.cast : ℤ → ZMod 7) * U7 = Matrix.fromBlocks J₁ 0 0 0 ∧
      (U_sq.det : ZMod 7) ≠ 0 ∧
      ((U_sq.submatrix id e)ᵀ * A * (U_sq.submatrix id e)).map (Int.cast : ℤ → ZMod 7) =
        Matrix.fromBlocks J₁ 0 0 0 := by
  classical
  let A7m : Matrix (Fin n) (Fin n) (ZMod 7) := A.map (Int.cast : ℤ → ZMod 7)
  obtain ⟨P7, d, hP7_det, hP7_diag⟩ := exists_congruent_diagonal A7m hA7_symm
  have hP7_unit : IsUnit P7.det := isUnit_iff_ne_zero.mpr hP7_det
  have hrank_d : Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (Matrix.diagonal d))) = r := by
    rw [← hP7_diag]
    apply le_antisymm
    · exact ((finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)).trans hrank_A7.le
    · have hA7_eq : A7m = (P7⁻¹)ᵀ * (P7ᵀ * A7m * P7) * P7⁻¹ := by
        calc
          A7m = 1 * A7m * 1 := by simp
          _ = ((P7⁻¹)ᵀ * P7ᵀ) * A7m * (P7 * P7⁻¹) := by
                rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv P7 hP7_unit,
                  Matrix.transpose_one]
          _ = (P7⁻¹)ᵀ * (P7ᵀ * A7m * P7) * P7⁻¹ := by simp only [Matrix.mul_assoc]
      rw [← hrank_A7]
      change Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin A7m)) ≤ _
      conv_lhs => rw [hA7_eq]
      exact (finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)
  obtain ⟨e, he_nz, he_z⟩ := exists_perm_diagonal_nonzero d hrank_d
  let U7 : Matrix (Fin n) (Fin r ⊕ Fin (n - r)) (ZMod 7) := P7.submatrix id e
  let U7inv : Matrix (Fin r ⊕ Fin (n - r)) (Fin n) (ZMod 7) := P7⁻¹.submatrix e id
  have hU7_mul : U7 * U7inv = 1 := by
    ext i j
    simp only [U7, U7inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp e (fun k => P7 i k * P7⁻¹ k j)]
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv P7 hP7_unit) i) j
    simpa [Matrix.mul_apply] using h1
  have hU7inv_mul : U7inv * U7 = 1 := by
    ext i j
    simp only [U7, U7inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul P7 hP7_unit) (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1 ⊢
    rw [h1]
    simp
  let J₁ : Matrix (Fin r) (Fin r) (ZMod 7) := Matrix.diagonal (fun i => d (e (Sum.inl i)))
  have hJ₁_symm : J₁.IsSymm := Matrix.isSymm_diagonal _
  have hJ₁_det : J₁.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => he_nz i
  have hU7_cong : U7ᵀ * A7m * U7 = Matrix.fromBlocks J₁ 0 0 0 := by
    have h1 : U7ᵀ * A7m * U7 = (P7ᵀ * A7m * P7).submatrix e e := by
      ext x y
      simp only [U7, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
    rw [h1, hP7_diag]
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.fromBlocks_apply₁₁, J₁]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, e.injective.ne (Sum.inl_injective.ne hij)]
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply]
        have hne : e (Sum.inl i) ≠ e (Sum.inr j) := e.injective.ne (by simp)
        rw [if_neg hne]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply]
        have hne : e (Sum.inr i) ≠ e (Sum.inl j) := e.injective.ne (by simp)
        rw [if_neg hne]
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply]
        split_ifs
        · exact he_z i
        · rfl
  let U_sq : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (P7 i j).val
  have hU_sq_mod7 : U_sq.map (Int.cast : ℤ → ZMod 7) = P7 := by
    ext i j; simp [U_sq]
  have hU_sq_det_mod7 : (U_sq.det : ZMod 7) = P7.det := by
    rw [← det_map_intCast U_sq, hU_sq_mod7]
  have hC_mod7 :
      ((U_sq.submatrix id e)ᵀ * A * (U_sq.submatrix id e)).map (Int.cast : ℤ → ZMod 7) =
        Matrix.fromBlocks J₁ 0 0 0 := by
    have hU_mod7 : (U_sq.submatrix id e).map (Int.cast : ℤ → ZMod 7) = U7 := by
      ext i j; simp [U7, U_sq]
    have hmap :
        ((U_sq.submatrix id e)ᵀ * A * (U_sq.submatrix id e)).map (Int.cast : ℤ → ZMod 7) =
          U7ᵀ * A7m * U7 := by
      change ((U_sq.submatrix id e)ᵀ * A * (U_sq.submatrix id e)).map (Int.castRingHom (ZMod 7)) = _
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
      change ((U_sq.submatrix id e).map (Int.cast : ℤ → ZMod 7))ᵀ * A7m *
        ((U_sq.submatrix id e).map (Int.cast : ℤ → ZMod 7)) = _
      rw [hU_mod7]
    rw [hmap, hU7_cong]
  have hP_det' : (U_sq.det : ZMod 7) ≠ 0 := by rw [hU_sq_det_mod7]; exact hP7_det
  exact ⟨e, U7, U7inv, J₁, U_sq, hU7_mul, hU7inv_mul, hJ₁_symm, hJ₁_det, hU7_cong, hP_det', hC_mod7⟩

/-- Key step (`ε₀ = ε₁ = +1` on `sys.A` at `rank_{F₇}(M_sS) = 13`):
There exists an invertible `ZMod 7` matrix `U7 : Matrix (Fin 22) (Fin 20 ⊕ Fin 2) (ZMod 7)` and
a symmetric nonsingular `20 × 20` matrix `J₁` over `ZMod 7` such that
`U7ᵀ * A7 sys * U7 = fromBlocks J₁ 0 0 0` AND `chi7 J₁.det = 1`. -/
theorem exists_unimodular_block_qr7 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (hr13 : rankMod7 (MsSMat S) = 13) :
    let sys := mkRank22System h
    ∃ (U7 : Matrix (Fin 22) (Fin 20 ⊕ Fin 2) (ZMod 7))
      (U7inv : Matrix (Fin 20 ⊕ Fin 2) (Fin 22) (ZMod 7))
      (J₁ : Matrix (Fin 20) (Fin 20) (ZMod 7)),
      U7 * U7inv = 1 ∧ U7inv * U7 = 1 ∧
      J₁.IsSymm ∧ J₁.det ≠ 0 ∧
      U7ᵀ * A7 sys * U7 = Matrix.fromBlocks J₁ 0 0 0 ∧
      chi7 J₁.det = 1 := by
  classical
  intro sys
  have hk2 : sys.k = 2 := by have := sys.hk_eq; omega
  have hrank_A7 : Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (A7 sys))) = 20 := by
    have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range (Matrix.mulVecLin (A7 sys)))
    rw [Module.finrank_fin_fun] at hsum
    have hq : Module.finrank (ZMod 7) (DiscSpace sys) = sys.k := finrank_discSpace sys
    change Module.finrank (ZMod 7) (DiscSpace sys) +
        Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (A7 sys))) = 22 at hsum
    omega
  obtain ⟨e, U7, U7inv, J₁, U_sq, hU7_mul, hU7inv_mul, hJ₁_symm, hJ₁_det, hU7_cong,
    hP_det', hC_mod7⟩ := exists_block_diag_lift (n := 22) (r := 20) sys.A (A7_isSymm sys) hrank_A7
  have hAdet49 : sys.A.det = 49 := by rw [sys.hA_det, hk2]; norm_num
  obtain ⟨V, hD₂₂_det_ne, hchi_eq⟩ :=
    dual_block_product_mod7 sys.A sys.B sys.hAB hAdet49 e U_sq J₁ hJ₁_det hP_det' hC_mod7
  let D₂₂_7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
    (V * sys.B * Vᵀ).toBlocks₂₂.map (Int.cast : ℤ → ZMod 7)
  -- Identify `D₂₂_7` with `discGramMat sys v` for the 2 rows `v i := (V mod 7) (.inr i)`.
  let v : Fin sys.k → (Fin 22 → ZMod 7) :=
    fun i a => (V (Sum.inr (finCongr hk2 i)) a : ZMod 7)
  have hD₂₂_eq_gram : discGramMat sys v = D₂₂_7.submatrix (finCongr hk2) (finCongr hk2) := by
    ext i j
    simp only [discGramMat, Matrix.of_apply, D₂₂_7, Matrix.submatrix_apply,
      Matrix.toBlocks₂₂, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, Matrix.mulVec, B7, v, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hv_indep : LinearIndependent (ZMod 7)
      (fun i : Fin sys.k => Submodule.Quotient.mk
        (p := LinearMap.range (Matrix.mulVecLin (A7 sys))) (v i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : ∑ j : Fin sys.k, c j • v j ∈ LinearMap.ker (Matrix.mulVecLin (B7 sys)) := by
      rw [← range_A7_eq_ker_B7 sys]
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (LinearMap.range (Matrix.mulVecLin (A7 sys))).mkQ (∑ j : Fin sys.k, c j • v j) = 0
      rw [map_sum]
      simpa [map_smul] using hc
    have hB0 : (B7 sys).mulVec (∑ j : Fin sys.k, c j • v j) = 0 := hmem
    have hQc : (discGramMat sys v).mulVec c = 0 := by
      ext i
      have h1 : ((discGramMat sys v).mulVec c) i = v i ⬝ᵥ (B7 sys).mulVec (∑ j : Fin sys.k, c j • v j) := by
        rw [Matrix.mulVec_sum, dotProduct_sum]
        change ∑ j : Fin sys.k, (v i ⬝ᵥ (B7 sys).mulVec (v j)) * c j = _
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
      rw [h1, hB0, dotProduct_zero]
      rfl
    have hgram_det : (discGramMat sys v).det ≠ 0 := by
      rw [hD₂₂_eq_gram, Matrix.det_submatrix_equiv_self]
      exact hD₂₂_det_ne
    have hc0 : c = 0 := by
      by_contra hne
      exact hgram_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hQc⟩)
    intro i; rw [hc0]; rfl
  -- By M8 (`r13_disc_det_qr7`), `chi7 (discGramMat sys v).det = 1`, hence `chi7 J₁.det = 1`!
  have hchi_D₂₂ : chi7 D₂₂_7.det = 1 := by
    have hM8 := (r13_disc_det_qr7 h hr13 v hv_indep).2.2
    rw [hD₂₂_eq_gram, Matrix.det_submatrix_equiv_self] at hM8
    exact hM8
  have hchi_J₁ : chi7 J₁.det = 1 := hchi_eq.trans hchi_D₂₂
  exact ⟨U7, U7inv, J₁, hU7_mul, hU7inv_mul, hJ₁_symm, hJ₁_det, hU7_cong, hchi_J₁⟩

/-- Polymorphic congruence determinant identity for `Wᵀ * J * W = fromBlocks 1 0 0 (c • M)`
with `e : n₁ ⊕ n₂ ≃ m`. Keeping `m, n₁, n₂` abstract ensures Lean's kernel never unfolds
`Matrix.det` on concrete `Fin 20` / `Fin 13`. -/
private lemma det_congruence_fromBlocks_smul
    {m n₁ n₂ : Type*} [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq m] [DecidableEq n₁] [DecidableEq n₂]
    (J : Matrix m m (ZMod 7)) (W : Matrix m (n₁ ⊕ n₂) (ZMod 7))
    (c : ZMod 7) (M : Matrix n₂ n₂ (ZMod 7)) (e : n₁ ⊕ n₂ ≃ m)
    (hW : Wᵀ * J * W = Matrix.fromBlocks (1 : Matrix n₁ n₁ (ZMod 7)) 0 0 (c • M)) :
    ∃ d : ZMod 7, d ^ 2 * J.det = c ^ Fintype.card n₂ * M.det := by
  let Wsq : Matrix m m (ZMod 7) := W.submatrix id e.symm
  refine ⟨Wsq.det, ?_⟩
  have hsub : Wsqᵀ * J * Wsq =
      (Matrix.fromBlocks (1 : Matrix n₁ n₁ (ZMod 7)) 0 0 (c • M)).submatrix e.symm e.symm := by
    rw [← hW]
    ext i j
    simp only [Wsq, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
  have hdet := congrArg Matrix.det hsub
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_smul] at hdet
  linear_combination hdet

/-- **M9 Headline Theorem 1 (`R13+Leg`, `ε₀ = ε₁ = +1` unconditionally on `QuotientSystem`):**
For every `(Q, S)` satisfying `QuotientSystem Q S` with `rankMod7 (MsSMat S) = 13`, and every
13-element pivot family `P : Fin 13 → Fin 42` whose `13 × 13` principal submatrix
`M_P = (MsSMat S).submatrix P P` is nonsingular mod 7, its determinant is a nonzero quadratic
residue mod 7: `chi7 ((M_P.map Int.cast).det) = 1`. -/
theorem r13_leg_pivot_qr7 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (hr13 : rankMod7 (MsSMat S) = 13)
    (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0) :
    chi7 (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det = 1 := by
  let sys := mkRank22System h
  obtain ⟨U7, U7inv, J₁, hU7_mul, hU7inv_mul, _, hJ₁_det, hU7_cong, hchi_J₁⟩ :=
    exists_unimodular_block_qr7 h hr13
  let f : ℤ →+* ZMod 7 := Int.castRingHom (ZMod 7)
  let M'7 : Matrix Ix Ix (ZMod 7) := (Mp_sys S).map f
  let R7 : Matrix (Fin 22) Ix (ZMod 7) := sys.R.map f
  let V7 : Matrix Ix Ix (ZMod 7) := V4Mat.map f
  let Ms7 : Matrix (Fin 42) (Fin 42) (ZMod 7) := (MsSMat S).map f
  let MP7 : Matrix (Fin 13) (Fin 13) (ZMod 7) := ((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)
  -- Express `M'7 = Lᵀ * J₁ * L` where `L` is the top 20 rows of `U7inv * R7`.
  have hA7_eq : A7 sys = U7invᵀ * Matrix.fromBlocks J₁ 0 0 0 * U7inv := by
    calc
      A7 sys = 1 * A7 sys * 1 := by simp
      _ = (U7invᵀ * U7ᵀ) * A7 sys * (U7 * U7inv) := by
            rw [← Matrix.transpose_mul, hU7_mul, Matrix.transpose_one]
      _ = U7invᵀ * (U7ᵀ * A7 sys * U7) * U7inv := by simp only [Matrix.mul_assoc]
      _ = U7invᵀ * Matrix.fromBlocks J₁ 0 0 0 * U7inv := by rw [hU7_cong]
  have hM'7_eq : M'7 = R7ᵀ * A7 sys * R7 := by
    have h1 := congrArg (fun M => M.map f) sys.hM_eq
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at h1
    exact h1
  let L : Matrix (Fin 20) Ix (ZMod 7) := Matrix.of fun i a => (U7inv * R7) (Sum.inl i) a
  have hM'7_L : M'7 = Lᵀ * J₁ * L := by
    rw [hM'7_eq, hA7_eq]
    have h1 : R7ᵀ * (U7invᵀ * Matrix.fromBlocks J₁ 0 0 0 * U7inv) * R7 =
        (U7inv * R7)ᵀ * Matrix.fromBlocks J₁ 0 0 0 * (U7inv * R7) := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [h1]
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, L, Matrix.of_apply]
  -- Congruence `V7 * M'7 * V7ᵀ = fromBlocks 1 0 0 (4 • Ms7)` restricted to `Fin 7 ⊕ Fin 13`.
  have hV7_cong : V7 * M'7 * V7ᵀ =
      Matrix.fromBlocks (1 : Matrix (Fin 7) (Fin 7) (ZMod 7)) 0 0 ((4 : ZMod 7) • Ms7) := by
    have h1 := congrArg (fun M => M.map f) (V4Mat_mul_Mp_mul_transpose S)
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at h1
    rw [h1]
    ext x y
    cases x <;> cases y <;>
      simp only [Ms7, f, Matrix.map_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul, map_zero, map_mul, map_ofNat]
    · split_ifs
      · decide
      · simp
  let idx20 : Fin 7 ⊕ Fin 13 → Ix := Sum.elim Sum.inl (fun j => Sum.inr (P j))
  let E20 : Matrix Ix (Fin 7 ⊕ Fin 13) (ZMod 7) := Matrix.of fun a b => if a = idx20 b then 1 else 0
  have hE20_block : E20ᵀ * (V7 * M'7 * V7ᵀ) * E20 =
      Matrix.fromBlocks (1 : Matrix (Fin 7) (Fin 7) (ZMod 7)) 0 0 ((4 : ZMod 7) • MP7) := by
    rw [hV7_cong]
    ext x y
    have hsub : (E20ᵀ * Matrix.fromBlocks (1 : Matrix (Fin 7) (Fin 7) (ZMod 7)) 0 0 ((4 : ZMod 7) • Ms7) * E20) x y =
        (Matrix.fromBlocks (1 : Matrix (Fin 7) (Fin 7) (ZMod 7)) 0 0 ((4 : ZMod 7) • Ms7)) (idx20 x) (idx20 y) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, E20, Matrix.of_apply]
      rw [Finset.sum_eq_single (idx20 y)]
      · simp [Finset.sum_ite_eq']
      · intro a _ ha; simp [ha]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hsub]
    cases x <;> cases y <;> simp [idx20, MP7, Ms7, f]
  -- Square `20 × 20` congruence via polymorphic `det_congruence_fromBlocks_smul`.
  let W : Matrix (Fin 20) (Fin 7 ⊕ Fin 13) (ZMod 7) := L * V7ᵀ * E20
  have hW_cong : Wᵀ * J₁ * W =
      Matrix.fromBlocks (1 : Matrix (Fin 7) (Fin 7) (ZMod 7)) 0 0 ((4 : ZMod 7) • MP7) := by
    rw [← hE20_block, hM'7_L]
    simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  obtain ⟨dW, hdW⟩ := det_congruence_fromBlocks_smul J₁ W 4 MP7 finSumFinEquiv hW_cong
  rw [Fintype.card_fin] at hdW
  have h4_13 : (4 : ZMod 7) ^ 13 = 4 := by decide
  have hdW_ne : dW ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul, h4_13] at hdW
    exact mul_ne_zero (by decide : (4 : ZMod 7) ≠ 0) hP_det hdW.symm
  have hchi := congrArg chi7 hdW
  rw [chi7_mul, chi7_mul, sq,
    chi7_sq_of_ne_zero dW hdW_ne, hchi_J₁, h4_13,
    show chi7 4 = 1 by decide, one_mul, one_mul] at hchi
  exact hchi.symm

end EpsilonEquality

/-! ## Section 2. Mod-49 Schur Complement, `Leg49`, and Direct Bridge to `Z2D1Reduction` -/

section SchurMod49

/-- Scaled integer Schur complement entry of `MsSMat S` with respect to a 13-element pivot `P`:
`schurEntry S P x y = det(M_P) * M_sS(x, y) - c_xᵀ adj(M_P) c_y`. -/
def schurEntry (S : Fin 42 → Fin 42 → ℤ) (P : Fin 13 → Fin 42) (x y : Fin 42) : ℤ :=
  let MP := (MsSMat S).submatrix P P
  let cx : Fin 13 → ℤ := fun i => MsSMat S (P i) x
  let cy : Fin 13 → ℤ := fun i => MsSMat S (P i) y
  MP.det * MsSMat S x y - cx ⬝ᵥ MP.adjugate.mulVec cy

/-- Exact integer mod-49 Schur form entry `J49 S P x y = schurEntry S P x y / 7`. -/
def J49 (S : Fin 42 → Fin 42 → ℤ) (P : Fin 13 → Fin 42) (x y : Fin 42) : ℤ :=
  schurEntry S P x y / 7

/-- Helper: `MsSMat S` is symmetric on any `QuotientSystem Q S`. -/
lemma MsSMat_isSymm {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : (MsSMat S).IsSymm := by
  rw [Matrix.IsSymm, MsSMat_eq S, Matrix.transpose_sub, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_smul, ConwayLattice.Order2Frame.SMat_symm h]

/-- Symmetry of `schurEntry` and `J49`. -/
lemma schurEntry_symm {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42) (x y : Fin 42) :
    schurEntry S P x y = schurEntry S P y x := by
  have hsym := MsSMat_isSymm h
  have hMs : ∀ a b, MsSMat S a b = MsSMat S b a := fun a b => by
    have := congrFun (congrFun hsym.eq b) a
    simpa [Matrix.transpose_apply] using this
  have hMP_sym : ((MsSMat S).submatrix P P).IsSymm := by
    ext i j; exact hMs (P j) (P i)
  have hadj_sym : ((MsSMat S).submatrix P P).adjugate.IsSymm := by
    rw [Matrix.IsSymm, Matrix.adjugate_transpose, hMP_sym.eq]
  dsimp only [schurEntry]
  rw [hMs x y]
  congr 1
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hadj_sym.eq]

lemma J49_symm {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42) (x y : Fin 42) :
    J49 S P x y = J49 S P y x := by
  unfold J49; rw [schurEntry_symm h P x y]

/-- Every scaled Schur entry `schurEntry S P x y` is divisible by `7` for any `13 × 13`
mod-7-nonsingular pivot `P` (using `r13_of_quotientSystem`: `rankMod7 (MsSMat S) ≤ 13`). -/
theorem schurEntry_dvd_seven {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (x y : Fin 42) :
    (7 : ℤ) ∣ schurEntry S P x y := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
  let f : ℤ →+* ZMod 7 := Int.castRingHom (ZMod 7)
  let MP : Matrix (Fin 13) (Fin 13) ℤ := (MsSMat S).submatrix P P
  let MP7 : Matrix (Fin 13) (Fin 13) (ZMod 7) := MP.map f
  let Ms7 : Matrix (Fin 42) (Fin 42) (ZMod 7) := (MsSMat S).map f
  let rIdx : Fin 13 ⊕ Fin 1 → Fin 42 := Sum.elim P (fun _ => x)
  let cIdx : Fin 13 ⊕ Fin 1 → Fin 42 := Sum.elim P (fun _ => y)
  let M14 : Matrix (Fin 13 ⊕ Fin 1) (Fin 13 ⊕ Fin 1) (ZMod 7) := Ms7.submatrix rIdx cIdx
  -- `rank(M14) ≤ rank(Ms7) ≤ 13 < 14`, so `M14.det = 0`.
  have hM14_det : M14.det = 0 := by
    by_contra hne
    have hunit : IsUnit M14.det := isUnit_iff_ne_zero.mpr hne
    have hsurj : LinearMap.range (Matrix.mulVecLin M14) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      refine ⟨M14⁻¹.mulVec v, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M14 hunit,
        Matrix.one_mulVec]
    have hr14 : Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin M14)) = 14 := by
      rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card]
      simp
    let PR : Matrix (Fin 13 ⊕ Fin 1) (Fin 42) (ZMod 7) :=
      Matrix.of fun i o => if o = rIdx i then 1 else 0
    let PC : Matrix (Fin 42) (Fin 13 ⊕ Fin 1) (ZMod 7) :=
      Matrix.of fun o j => if o = cIdx j then 1 else 0
    have hM14_eq : M14 = PR * Ms7 * PC := by
      ext i j
      simp only [M14, Matrix.submatrix_apply, Matrix.mul_apply, PR, PC, Matrix.of_apply]
      rw [Finset.sum_eq_single (cIdx j)]
      · simp [Finset.sum_ite_eq']
      · intro o _ ho; simp [ho]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hle : Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin M14)) ≤
        rankMod7 (MsSMat S) := by
      rw [hM14_eq]
      exact (finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)
    have hr_le := (r13_of_quotientSystem h).2
    omega
  -- Block Schur complement formula on `M14` over `ZMod 7`.
  have hM14_blocks : M14 = Matrix.fromBlocks MP7
      (Matrix.of fun i (_ : Fin 1) => Ms7 (P i) y)
      (Matrix.of fun (_ : Fin 1) j => Ms7 x (P j))
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => Ms7 x y) := by
    ext a b; cases a <;> cases b <;> simp [M14, MP7, MP, rIdx, cIdx, Ms7, f]
  have hMP7_det_ne : MP7.det ≠ 0 := by
    have hMP7_eq : MP7 = ((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7) := by
      ext i j; rfl
    rw [hMP7_eq]
    exact hP_det
  have hblk_det : (Matrix.fromBlocks MP7
      (Matrix.of fun i (_ : Fin 1) => Ms7 (P i) y)
      (Matrix.of fun (_ : Fin 1) j => Ms7 x (P j))
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => Ms7 x y)).det = 0 := by
    rw [← hM14_blocks]; exact hM14_det
  have hschur0 := det_fromBlocks_fin1_field MP7
    (Matrix.of fun i (_ : Fin 1) => Ms7 (P i) y)
    (Matrix.of fun (_ : Fin 1) j => Ms7 x (P j))
    (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => Ms7 x y)
    hMP7_det_ne hblk_det
  have hMs_sym : ∀ a b, Ms7 a b = Ms7 b a := fun a b => by
    have h1 := congrFun (congrFun (MsSMat_isSymm h).eq b) a
    simpa [Ms7, f, Matrix.transpose_apply] using congrArg f h1
  have hval_zero : MP7.det * Ms7 x y -
      (fun i => Ms7 (P i) x) ⬝ᵥ MP7.adjugate.mulVec (fun j => Ms7 (P j) y) = 0 := by
    have hterm : ((Matrix.of fun (_ : Fin 1) j => Ms7 x (P j)) * MP7.adjugate *
        (Matrix.of fun i (_ : Fin 1) => Ms7 (P i) y)) 0 0 =
        (fun i => Ms7 (P i) x) ⬝ᵥ MP7.adjugate.mulVec (fun j => Ms7 (P j) y) := by
      simp only [Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hMs_sym x (P j)]; ring
    rw [hterm] at hschur0
    exact hschur0
  have hcast : ((schurEntry S P x y : ℤ) : ZMod 7) =
      MP7.det * Ms7 x y - (fun i => Ms7 (P i) x) ⬝ᵥ MP7.adjugate.mulVec (fun j => Ms7 (P j) y) := by
    have hdet_map : (MP.det : ZMod 7) = MP7.det := (det_map_hom f MP).symm
    have hadj_map : MP.adjugate.map f = MP7.adjugate := (adjugate_map_hom f MP).symm
    have h1 : ((MP.det * MsSMat S x y : ℤ) : ZMod 7) = MP7.det * Ms7 x y := by
      rw [Int.cast_mul, hdet_map]; rfl
    have h2 : (((fun i => MsSMat S (P i) x) ⬝ᵥ MP.adjugate.mulVec (fun j => MsSMat S (P j) y) : ℤ) : ZMod 7) =
        (fun i => Ms7 (P i) x) ⬝ᵥ MP7.adjugate.mulVec (fun j => Ms7 (P j) y) := by
      simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => congrArg (Ms7 (P i) x * ·) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij := congrFun (congrFun hadj_map i) j
      simp only [Matrix.map_apply, f, Int.coe_castRingHom] at hij
      rw [hij]
      rfl
    unfold schurEntry
    change ((MP.det * MsSMat S x y -
      (fun i => MsSMat S (P i) x) ⬝ᵥ MP.adjugate.mulVec (fun j => MsSMat S (P j) y) : ℤ) : ZMod 7) = _
    rw [Int.cast_sub, h1, h2]
  rw [hcast, hval_zero]

/-- **M9 Headline Theorem 2 (`Leg49` unconditionally on `QuotientSystem` at `rank_{F₇}(M_sS) = 13`):**
For every `(Q, S)` satisfying `QuotientSystem Q S` with `rankMod7 (MsSMat S) = 13`, every
mod-7-nonsingular `13 × 13` pivot `P`, and every pair `o₁, o₂ : Fin 42`, the `2 × 2` determinant
`a*c - b*b` of the integer mod-49 Schur form `J49` on `{o₁, o₂}` is a square modulo 7:
`(a*c - b*b) % 7 ∈ {0, 1, 2, 4}`. -/
theorem leg49_schur_det_qr7 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (hr13 : rankMod7 (MsSMat S) = 13)
    (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (o₁ o₂ : Fin 42) :
    let a := J49 S P o₁ o₁
    let b := J49 S P o₁ o₂
    let c := J49 S P o₂ o₂
    (a * c - b * b) % 7 = 0 ∨ (a * c - b * b) % 7 = 1 ∨
    (a * c - b * b) % 7 = 2 ∨ (a * c - b * b) % 7 = 4 := by
  intro a b c
  let sys := mkRank22System h
  have hk2 : sys.k = 2 := by have := sys.hk_eq; omega
  let MP : Matrix (Fin 13) (Fin 13) ℤ := (MsSMat S).submatrix P P
  let MP7 : Matrix (Fin 13) (Fin 13) (ZMod 7) := MP.map (Int.cast : ℤ → ZMod 7)
  have hMP_det_ne : MP.det ≠ 0 := by
    intro h0
    have h1 := det_map_hom (Int.castRingHom (ZMod 7)) MP
    rw [h0, map_zero] at h1
    have h2 : MP.map (Int.castRingHom (ZMod 7)) = MP7 := by ext i j; rfl
    rw [h2] at h1
    exact hP_det h1
  -- Build the `22 × 22` principal submatrix `M22` of `V4Mat * Mp_sys S * V4Matᵀ` on
  -- `Fin 7 ⊕ (Fin 13 ⊕ Fin 2)` indexed by `inl`, `P`, and `![o₁, o₂]`.
  let pair : Fin 2 → Fin 42 := ![o₁, o₂]
  let idx15 : Fin 13 ⊕ Fin 2 → Fin 42 := Sum.elim P pair
  let idx22 : Fin 7 ⊕ (Fin 13 ⊕ Fin 2) → Ix := Sum.elim Sum.inl (fun t => Sum.inr (idx15 t))
  let M15 : Matrix (Fin 13 ⊕ Fin 2) (Fin 13 ⊕ Fin 2) ℤ := (MsSMat S).submatrix idx15 idx15
  let M22 : Matrix (Fin 7 ⊕ (Fin 13 ⊕ Fin 2)) (Fin 7 ⊕ (Fin 13 ⊕ Fin 2)) ℤ :=
    (V4Mat * Mp_sys S * V4Matᵀ).submatrix idx22 idx22
  -- 1. Factor `M22 = Kᵀ * sys.A * K`, so `M22.det = Ksq.det ^ 2 * 49`.
  let E22 : Matrix Ix (Fin 7 ⊕ (Fin 13 ⊕ Fin 2)) ℤ :=
    Matrix.of fun x y => if x = idx22 y then 1 else 0
  let K : Matrix (Fin 22) (Fin 7 ⊕ (Fin 13 ⊕ Fin 2)) ℤ := sys.R * V4Matᵀ * E22
  have hM22_eq_K : M22 = Kᵀ * sys.A * K := by
    have hsub : M22 = E22ᵀ * (V4Mat * Mp_sys S * V4Matᵀ) * E22 :=
      submatrix_eq_E_mul (V4Mat * Mp_sys S * V4Matᵀ) idx22
    rw [hsub, sys.hM_eq]
    simp only [K, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  let e22 : Fin 7 ⊕ (Fin 13 ⊕ Fin 2) ≃ Fin 22 :=
    (Equiv.sumCongr (Equiv.refl (Fin 7)) finSumFinEquiv).trans finSumFinEquiv
  let Ksq : Matrix (Fin 22) (Fin 22) ℤ := K.submatrix id e22.symm
  have hM22_det_K : M22.det = Ksq.det ^ 2 * 49 := by
    have hsub : Ksqᵀ * sys.A * Ksq = M22.submatrix e22.symm e22.symm := by
      rw [hM22_eq_K]
      ext i j
      simp only [Ksq, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
    have hdet := congrArg Matrix.det hsub
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self,
      sys.hA_det, hk2] at hdet
    linarith
  -- 2. Block form of `M22`: `M22 = fromBlocks (64 • I_7) 0 0 (4 • M15)`,
  -- so `M22.det = 64 ^ 7 * 4 ^ 15 * M15.det`.
  have hM22_blocks : M22 =
      Matrix.fromBlocks ((64 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)) 0 0 ((4 : ℤ) • M15) := by
    ext x y
    simp only [M22, Matrix.submatrix_apply, V4Mat_mul_Mp_mul_transpose S]
    cases x <;> cases y <;>
      simp only [idx22, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul,
        M15, Matrix.submatrix_apply]
  have hM22_det_M15 : M22.det = 64 ^ 7 * 4 ^ 15 * M15.det := by
    rw [hM22_blocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one,
      Matrix.det_smul, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    ring
  -- 3. Block Schur determinant of `M15`: `MP.det * M15.det = 49 * Q2.det` where `Q2 = !![a, b; b, c]`.
  let Q2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => J49 S P (pair i) (pair j)
  have hQ2_det : Q2.det = a * c - b * b := by
    rw [Matrix.det_fin_two]
    have hba : J49 S P o₂ o₁ = b := J49_symm h P o₂ o₁
    simp only [Q2, Matrix.of_apply, pair, Matrix.cons_val_zero, Matrix.cons_val_one, hba]
    rfl
  let C12 : Matrix (Fin 13) (Fin 2) ℤ := Matrix.of fun i j => MsSMat S (P i) (pair j)
  let C21 : Matrix (Fin 2) (Fin 13) ℤ := Matrix.of fun i j => MsSMat S (pair i) (P j)
  let C22 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => MsSMat S (pair i) (pair j)
  have hM15_blocks : M15 = Matrix.fromBlocks MP C12 C21 C22 := by
    ext x y; cases x <;> cases y <;> simp [M15, MP, C12, C21, C22, idx15]
  have h7Q2 : (7 : ℤ) • Q2 = MP.det • C22 - C21 * MP.adjugate * C12 := by
    have hMs_sym : ∀ u v, MsSMat S u v = MsSMat S v u := fun u v => by
      have := congrFun (congrFun (MsSMat_isSymm h).eq v) u
      simpa [Matrix.transpose_apply] using this
    ext i j
    have hdvd := schurEntry_dvd_seven h P hP_det (pair i) (pair j)
    have h7eq : 7 * J49 S P (pair i) (pair j) = schurEntry S P (pair i) (pair j) :=
      Int.mul_ediv_cancel' hdvd
    have hdot : (fun r => MsSMat S (P r) (pair i)) ⬝ᵥ
        MP.adjugate.mulVec (fun s => MsSMat S (P s) (pair j)) =
          (C21 * MP.adjugate * C12) i j := by
      simp only [dotProduct, Matrix.mulVec, C21, C12, Matrix.mul_apply, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [hMs_sym (pair i) (P s)]; ring
    change 7 * J49 S P (pair i) (pair j) =
      MP.det * MsSMat S (pair i) (pair j) - (C21 * MP.adjugate * C12) i j
    rw [h7eq, ← hdot]
    rfl
  have hM15_schur : MP.det * M15.det = 49 * Q2.det := by
    have hschur := det_fromBlocks_fin2_int MP C12 C21 C22 hMP_det_ne
    rw [← hM15_blocks, ← h7Q2, Matrix.det_smul, Fintype.card_fin] at hschur
    linarith
  -- 4. Combine `Ksq.det^2 * 49 = 64^7 * 4^15 * M15.det` and `MP.det * M15.det = 49 * Q2.det`!
  have hkey_int : Ksq.det ^ 2 * MP.det = 64 ^ 7 * 4 ^ 15 * Q2.det := by
    have h49 : (49 : ℤ) * (Ksq.det ^ 2 * MP.det) = 49 * (64 ^ 7 * 4 ^ 15 * Q2.det) := by
      calc
        49 * (Ksq.det ^ 2 * MP.det) = (Ksq.det ^ 2 * 49) * MP.det := by ring
        _ = M22.det * MP.det := by rw [← hM22_det_K]
        _ = (64 ^ 7 * 4 ^ 15 * M15.det) * MP.det := by rw [hM22_det_M15]
        _ = 64 ^ 7 * 4 ^ 15 * (MP.det * M15.det) := by ring
        _ = 64 ^ 7 * 4 ^ 15 * (49 * Q2.det) := by rw [hM15_schur]
        _ = 49 * (64 ^ 7 * 4 ^ 15 * Q2.det) := by ring
    exact mul_left_cancel₀ (by decide : (49 : ℤ) ≠ 0) h49
  -- 5. Reduce mod 7 using `64^7 * 4^15 ≡ 1 (mod 7)` and `r13_leg_pivot_qr7` (`chi7 MP7.det = 1`)!
  have hQ2_mod7 : (Q2.det : ZMod 7) = (Ksq.det : ZMod 7) ^ 2 * MP7.det := by
    have h1 := congrArg (Int.cast : ℤ → ZMod 7) hkey_int
    have hMP_map : (MP.det : ZMod 7) = MP7.det := by
      rw [show (MP.det : ZMod 7) = (Int.castRingHom (ZMod 7)) MP.det from rfl,
        ← det_map_hom (Int.castRingHom (ZMod 7)) MP]
      exact congrArg Matrix.det (by ext i j; rfl)
    simp only [Int.cast_mul, Int.cast_pow, hMP_map] at h1
    rw [show ((64 : ℤ) : ZMod 7) ^ 7 * ((4 : ℤ) : ZMod 7) ^ 15 = 1 by decide, one_mul] at h1
    exact h1.symm
  have hchi_MP : chi7 MP7.det = 1 := r13_leg_pivot_qr7 h hr13 P hP_det
  have hchi_Q2 : chi7 (Q2.det : ZMod 7) = 0 ∨ chi7 (Q2.det : ZMod 7) = 1 := by
    rw [hQ2_mod7, chi7_mul, hchi_MP, mul_one]
    by_cases hk0 : (Ksq.det : ZMod 7) = 0
    · left; rw [hk0, zero_pow two_ne_zero]; decide
    · right; rw [sq]; exact chi7_sq_of_ne_zero _ hk0
  have hQR_zmod : (Q2.det : ZMod 7) = 0 ∨ (Q2.det : ZMod 7) = 1 ∨
      (Q2.det : ZMod 7) = 2 ∨ (Q2.det : ZMod 7) = 4 := by
    have haux : ∀ t : ZMod 7,
        (chi7 t = 0 ∨ chi7 t = 1) →
          t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 4 := by decide
    exact haux (Q2.det : ZMod 7) hchi_Q2
  rw [← hQ2_det]
  have heq_mod : ∀ r : ℕ, r < 7 → (Q2.det : ZMod 7) = (r : ZMod 7) → Q2.det % 7 = (r : ℤ) := by
    intro r hr heq
    have hdvd : (7 : ℤ) ∣ Q2.det - (r : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      rw [Int.cast_sub, heq, Int.cast_natCast, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    have hrew : Q2.det = (r : ℤ) + 7 * t := by linarith
    rw [hrew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rcases hQR_zmod with h0 | h1 | h2 | h4
  · left; exact heq_mod 0 (by decide) (by simpa using h0)
  · right; left; exact heq_mod 1 (by decide) (by simpa using h1)
  · right; right; left; exact heq_mod 2 (by decide) (by simpa using h2)
  · right; right; right; exact heq_mod 4 (by decide) (by simpa using h4)

/-- **M9 Bridge 1 (to `Z2D1Reduction.val7_odd_mod343`):**
At `rank_{F₇}(M_sS) = 13`, for any mod-7-nonsingular `13 × 13` pivot `P` and any pair `o₁, o₂`
whose mod-49 Schur form `J49` is nonsingular mod 7, if `49` divides `7 * (a x² + 2 b x y + c y²)`,
then `7 ∣ x`, `7 ∣ y`, and `343` divides `7 * (a x² + 2 b x y + c y²)`. -/
theorem r13_schur_val7_odd_mod343 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (hr13 : rankMod7 (MsSMat S) = 13)
    (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (o₁ o₂ : Fin 42)
    (hdet_ne : (J49 S P o₁ o₁ * J49 S P o₂ o₂ - J49 S P o₁ o₂ * J49 S P o₁ o₂) % 7 ≠ 0)
    (x y : ℤ)
    (hq : (49 : ℤ) ∣ 7 * (J49 S P o₁ o₁ * x * x + 2 * J49 S P o₁ o₂ * x * y +
      J49 S P o₂ o₂ * y * y)) :
    (7 : ℤ) ∣ x ∧ (7 : ℤ) ∣ y ∧
    (343 : ℤ) ∣ 7 * (J49 S P o₁ o₁ * x * x + 2 * J49 S P o₁ o₂ * x * y +
      J49 S P o₂ o₂ * y * y) := by
  have hqr := leg49_schur_det_qr7 h hr13 P hP_det o₁ o₂
  have hdet_qr : (J49 S P o₁ o₁ * J49 S P o₂ o₂ - J49 S P o₁ o₂ * J49 S P o₁ o₂) % 7 = 1 ∨
      (J49 S P o₁ o₁ * J49 S P o₂ o₂ - J49 S P o₁ o₂ * J49 S P o₁ o₂) % 7 = 2 ∨
      (J49 S P o₁ o₁ * J49 S P o₂ o₂ - J49 S P o₁ o₂ * J49 S P o₁ o₂) % 7 = 4 :=
    hqr.resolve_left hdet_ne
  exact val7_odd_mod343 (J49 S P o₁ o₁) (J49 S P o₁ o₂) (J49 S P o₂ o₂) x y hdet_qr hq

/-- Helper: `mod7n z` preserves congruence mod 7 for `a * c - b * b`. -/
private lemma mod7n_det_emod (a b c : ℤ) :
    (((mod7n a).val : ℤ) * (mod7n c).val - ((mod7n b).val : ℤ) * (mod7n b).val) % 7 =
      (a * c - b * b) % 7 := by
  have hspec : ∀ z : ℤ, ((mod7n z).val : ℤ) = z % 7 := fun z =>
    Int.toNat_of_nonneg (Int.emod_nonneg z (by decide : (7 : ℤ) ≠ 0))
  rw [hspec a, hspec b, hspec c]
  have h1 : (a % 7 * (c % 7) - b % 7 * (b % 7)) % 7 =
      ((a % 7 * (c % 7)) % 7 - (b % 7 * (b % 7)) % 7) % 7 := Int.sub_emod _ _ 7
  have h2 : (a * c - b * b) % 7 = ((a * c) % 7 - (b * b) % 7) % 7 := Int.sub_emod _ _ 7
  rw [h1, h2, ← Int.mul_emod a c 7, ← Int.mul_emod b b 7]

/-- **M9 Bridge 2 (to `Z2D1Reduction.anisotropic_qr7`):**
At `rank_{F₇}(M_sS) = 13`, for any mod-7-nonsingular `13 × 13` pivot `P` and any pair `o₁, o₂`
whose mod-49 Schur form `J49` is nonsingular mod 7, its mod-7 reduction is anisotropic. -/
theorem r13_schur_anisotropic_mod7 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (hr13 : rankMod7 (MsSMat S) = 13)
    (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (o₁ o₂ : Fin 42)
    (hdet_ne : (J49 S P o₁ o₁ * J49 S P o₂ o₂ - J49 S P o₁ o₂ * J49 S P o₁ o₂) % 7 ≠ 0)
    (x y : Fin 7)
    (hq : (((mod7n (J49 S P o₁ o₁)).val : ℤ) * x.val * x.val +
      2 * ((mod7n (J49 S P o₁ o₂)).val : ℤ) * x.val * y.val +
      ((mod7n (J49 S P o₂ o₂)).val : ℤ) * y.val * y.val) % 7 = 0) :
    x = 0 ∧ y = 0 := by
  have hqr := (leg49_schur_det_qr7 h hr13 P hP_det o₁ o₂).resolve_left hdet_ne
  rw [← mod7n_det_emod] at hqr
  exact anisotropic_qr7 (mod7n (J49 S P o₁ o₁)) (mod7n (J49 S P o₁ o₂))
    (mod7n (J49 S P o₂ o₂)) x y hqr hq

/-- **M9 Bridge 3 (to `Z2D1Reduction.leg49_minor_qr7`):**
At `rank_{F₇}(M_sS) = 13`, for any mod-7-nonsingular `13 × 13` pivot `P` and any pair `o₁, o₂`
whose mod-49 Schur form `J49` is nonsingular mod 7, every `2 × 2` Gram minor of the mod-7
reduction stays in `{0, 1, 2, 4} (mod 7)`. -/
theorem r13_schur_leg49_minor_qr7 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (hr13 : rankMod7 (MsSMat S) = 13)
    (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (o₁ o₂ : Fin 42)
    (hdet_ne : (J49 S P o₁ o₁ * J49 S P o₂ o₂ - J49 S P o₁ o₂ * J49 S P o₁ o₂) % 7 ≠ 0)
    (u1 u2 v1 v2 : Fin 7) :
    let a := mod7n (J49 S P o₁ o₁)
    let b := mod7n (J49 S P o₁ o₂)
    let c := mod7n (J49 S P o₂ o₂)
    (Matrix99.Z2D1Reduction.qJ a.val b.val c.val u1.val u2.val *
        Matrix99.Z2D1Reduction.qJ a.val b.val c.val v1.val v2.val -
      Matrix99.Z2D1Reduction.bilinJ a.val b.val c.val u1.val u2.val v1.val v2.val *
        Matrix99.Z2D1Reduction.bilinJ a.val b.val c.val u1.val u2.val v1.val v2.val) % 7 = 0 ∨
    (Matrix99.Z2D1Reduction.qJ a.val b.val c.val u1.val u2.val *
        Matrix99.Z2D1Reduction.qJ a.val b.val c.val v1.val v2.val -
      Matrix99.Z2D1Reduction.bilinJ a.val b.val c.val u1.val u2.val v1.val v2.val *
        Matrix99.Z2D1Reduction.bilinJ a.val b.val c.val u1.val u2.val v1.val v2.val) % 7 = 1 ∨
    (Matrix99.Z2D1Reduction.qJ a.val b.val c.val u1.val u2.val *
        Matrix99.Z2D1Reduction.qJ a.val b.val c.val v1.val v2.val -
      Matrix99.Z2D1Reduction.bilinJ a.val b.val c.val u1.val u2.val v1.val v2.val *
        Matrix99.Z2D1Reduction.bilinJ a.val b.val c.val u1.val u2.val v1.val v2.val) % 7 = 2 ∨
    (Matrix99.Z2D1Reduction.qJ a.val b.val c.val u1.val u2.val *
        Matrix99.Z2D1Reduction.qJ a.val b.val c.val v1.val v2.val -
      Matrix99.Z2D1Reduction.bilinJ a.val b.val c.val u1.val u2.val v1.val v2.val *
        Matrix99.Z2D1Reduction.bilinJ a.val b.val c.val u1.val u2.val v1.val v2.val) % 7 = 4 := by
  have hqr := (leg49_schur_det_qr7 h hr13 P hP_det o₁ o₂).resolve_left hdet_ne
  rw [← mod7n_det_emod] at hqr
  exact leg49_minor_qr7 (mod7n (J49 S P o₁ o₁)) (mod7n (J49 S P o₁ o₂))
    (mod7n (J49 S P o₂ o₂)) u1 u2 v1 v2 hqr

end SchurMod49

/-! ## Section 3. Exact 2D Anisotropic Factorization, Unconditional `Val7_Odd`, and `Rank2_49` -/

section AnisotropicFactorizationAndRank2

/-- Any mod-7-nonsingular `13 × 13` principal submatrix of `MsSMat S` forces
`rankMod7 (MsSMat S) = 13` (combining the lower bound `13` with M8's `rankMod7 ≤ 13`). -/
theorem rankMod7_eq_13_of_pivot13 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0) :
    rankMod7 (MsSMat S) = 13 := by
  let MP7 : Matrix (Fin 13) (Fin 13) (ZMod 7) :=
    ((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)
  have hunit : IsUnit MP7.det := isUnit_iff_ne_zero.mpr hP_det
  have hsurj : LinearMap.range (Matrix.mulVecLin MP7) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨MP7⁻¹.mulVec y, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MP7 hunit,
      Matrix.one_mulVec]
  have hr13 : rankMod7 ((MsSMat S).submatrix P P) = 13 := by
    unfold rankMod7
    change Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin MP7)) = 13
    rw [hsurj, finrank_top, Module.finrank_fin_fun]
  let E : Matrix (Fin 42) (Fin 13) (ZMod 7) := Matrix.of fun o i => if o = P i then 1 else 0
  have hMP7_sub : MP7 = ((MsSMat S).map (Int.cast : ℤ → ZMod 7)).submatrix P P := by ext i j; rfl
  have hsub : MP7 = Eᵀ * ((MsSMat S).map (Int.cast : ℤ → ZMod 7)) * E := by
    rw [hMP7_sub]
    simpa [E] using submatrix_eq_E_mul ((MsSMat S).map (Int.cast : ℤ → ZMod 7)) P
  have hle : rankMod7 ((MsSMat S).submatrix P P) ≤ rankMod7 (MsSMat S) := by
    unfold rankMod7
    change Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin MP7)) ≤ _
    rw [hsub]
    exact (finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)
  have hup := (r13_of_quotientSystem h).2
  omega

/-- Helper: if `(a : ZMod 7) ≠ 0` and `7^m ∣ a * z`, then `7^m ∣ z`. -/
private lemma dvd_pow_seven_of_mul_coprime {a z : ℤ} (ha : (a : ZMod 7) ≠ 0) :
    ∀ {m : ℕ}, ((7 : ℤ) ^ m) ∣ a * z → ((7 : ℤ) ^ m) ∣ z
  | 0, _ => one_dvd z
  | m + 1, hdvd => by
    have h7az : (7 : ℤ) ∣ a * z :=
      dvd_trans ⟨(7 : ℤ) ^ m, by rw [pow_succ']⟩ hdvd
    have h0 : ((a * z : ℤ) : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h7az
    rw [Int.cast_mul] at h0
    have hz0 : (z : ZMod 7) = 0 := (mul_eq_zero.mp h0).resolve_left ha
    obtain ⟨z', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hz0
    have hdvd' : ((7 : ℤ) ^ m) ∣ a * z' := by
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨t, ?_⟩
      apply mul_left_cancel₀ (by decide : (7 : ℤ) ≠ 0)
      calc
        7 * (a * z') = a * (7 * z') := by ring
        _ = 7 ^ (m + 1) * t := ht
        _ = 7 * (7 ^ m * t) := by rw [pow_succ']; ring
    obtain ⟨u, hu⟩ := dvd_pow_seven_of_mul_coprime ha hdvd'
    exact ⟨u, by rw [hu, pow_succ']; ring⟩

/-- Helper: if `chi7 (a : ZMod 7) = 1` for an integer `a`, then `a % 7 ∈ {1, 2, 4}`. -/
private lemma int_emod7_qr_of_chi7_eq_one {a : ℤ} (hchi : chi7 (a : ZMod 7) = 1) :
    a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4 := by
  have haux : ∀ t : ZMod 7, chi7 t = 1 → t = 1 ∨ t = 2 ∨ t = 4 := by decide
  have heq_mod : ∀ r : ℕ, r < 7 → (a : ZMod 7) = (r : ZMod 7) → a % 7 = (r : ℤ) := by
    intro r hr heq
    have hdvd : (7 : ℤ) ∣ a - (r : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      rw [Int.cast_sub, heq, Int.cast_natCast, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    have hrew : a = (r : ℤ) + 7 * t := by linarith
    rw [hrew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rcases haux (a : ZMod 7) hchi with h1 | h2 | h4
  · left; exact heq_mod 1 (by decide) (by simpa using h1)
  · right; left; exact heq_mod 2 (by decide) (by simpa using h2)
  · right; right; exact heq_mod 4 (by decide) (by simpa using h4)

/-- Helper: block-diagonal matrix `fromBlocks G1 0 0 G2` over `ZMod 7` with invertible `G1`
satisfies `finrank (range (fromBlocks G1 0 0 G2)) = Fintype.card α + finrank (range G2)`. -/
private lemma finrank_range_fromBlocks_diag {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (G1 : Matrix α α (ZMod 7)) (G2 : Matrix β β (ZMod 7)) (hG1 : G1.det ≠ 0) :
    Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (Matrix.fromBlocks G1 0 0 G2))) =
      Fintype.card α + Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin G2)) := by
  have hG1u : IsUnit G1.det := isUnit_iff_ne_zero.mpr hG1
  let eSum : (α ⊕ β → ZMod 7) ≃ₗ[ZMod 7] (α → ZMod 7) × (β → ZMod 7) :=
    LinearEquiv.sumArrowLequivProdArrow α β (ZMod 7) (ZMod 7)
  have happly : ∀ v : α ⊕ β → ZMod 7,
      eSum ((Matrix.fromBlocks G1 0 0 G2).mulVec v) =
        (G1.mulVec (fun a => v (Sum.inl a)), G2.mulVec (fun b => v (Sum.inr b))) := by
    intro v
    ext i
    · change ((Matrix.fromBlocks G1 0 0 G2).mulVec v) (Sum.inl i) = G1.mulVec (fun a => v (Sum.inl a)) i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · change ((Matrix.fromBlocks G1 0 0 G2).mulVec v) (Sum.inr i) = G2.mulVec (fun b => v (Sum.inr b)) i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  let φ : LinearMap.range (Matrix.mulVecLin (Matrix.fromBlocks G1 0 0 G2)) ≃ₗ[ZMod 7]
      (α → ZMod 7) × LinearMap.range (Matrix.mulVecLin G2) :=
    { toFun := fun x =>
        ⟨(eSum x.1).1, ⟨(eSum x.1).2, by
          rcases x.2 with ⟨v, hv⟩
          rw [← hv, Matrix.mulVecLin_apply, happly v]
          exact ⟨fun b => v (Sum.inr b), rfl⟩⟩⟩
      invFun := fun p =>
        ⟨eSum.symm (p.1, p.2.1), by
          rcases p.2.2 with ⟨w, hw⟩
          refine ⟨Sum.elim (G1⁻¹.mulVec p.1) w, ?_⟩
          apply eSum.injective
          rw [LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, happly]
          ext i
          · simp only [Sum.elim_inl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G1 hG1u,
              Matrix.one_mulVec]
          · simpa using congrFun hw i⟩
      map_add' := fun _ _ => by ext <;> simp
      map_smul' := fun _ _ => by ext <;> simp
      left_inv := fun x => by
        apply Subtype.ext
        exact eSum.symm_apply_apply x.1
      right_inv := fun p => by
        ext i
        · simp [eSum]
        · simp [eSum] }
  rw [φ.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card]

/-- Polymorphic determinant identity for the `22 × 22` orthogonal block splitting
`Tᵀ * A * T = fromBlocks G20 0 0 (7 • Q₂)` with `A.det = 49`, keeping the `20`-index abstract. -/
private lemma det_orth_split_fin2 {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℤ) (T : Matrix n (m ⊕ Fin 2) ℤ) (G1 : Matrix m m ℤ)
    (Q2 : Matrix (Fin 2) (Fin 2) ℤ) (e : m ⊕ Fin 2 ≃ n)
    (hAdet : A.det = 49)
    (hcong : Tᵀ * A * T = Matrix.fromBlocks G1 0 0 ((7 : ℤ) • Q2)) :
    (T.submatrix id e.symm).det ^ 2 = G1.det * Q2.det := by
  let Tsq : Matrix n n ℤ := T.submatrix id e.symm
  have hsub : Tsqᵀ * A * Tsq = (Matrix.fromBlocks G1 0 0 ((7 : ℤ) • Q2)).submatrix e.symm e.symm := by
    rw [← hcong]
    ext i j
    simp only [Tsq, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
  have hdet := congrArg Matrix.det hsub
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin, hAdet] at hdet
  apply mul_left_cancel₀ (by decide : (49 : ℤ) ≠ 0)
  calc
    49 * Tsq.det ^ 2 = Tsq.det * 49 * Tsq.det := by ring
    _ = G1.det * (7 ^ 2 * Q2.det) := hdet
    _ = 49 * (G1.det * Q2.det) := by ring

/-- Polymorphic nonsingularity mod 7 of a block column matrix `[W | Z]` when `(x, y) ↦ W x + Z₀ y`
is injective over `ZMod 7`. Keeping `n, m, d` abstract avoids unfolding concrete matrices in `whnf`. -/
private lemma det_submatrix_ne_zero_of_split_inj {n m d : Type*}
    [Fintype n] [Fintype m] [Fintype d] [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (W : Matrix n m (ZMod 7)) (Z0 : Matrix n d (ZMod 7))
    (ed : Fin 2 ≃ d) (e : m ⊕ Fin 2 ≃ n)
    (hinj : ∀ (x : m → ZMod 7) (y : d → ZMod 7), W.mulVec x + Z0.mulVec y = 0 → x = 0 ∧ y = 0)
    (T : Matrix n (m ⊕ Fin 2) ℤ)
    (hTW : ∀ i a, (T i (Sum.inl a) : ZMod 7) = W i a)
    (hTZ : ∀ i b, (T i (Sum.inr b) : ZMod 7) = Z0 i (ed b)) :
    ((T.submatrix id e.symm).det : ZMod 7) ≠ 0 := by
  let Tsq : Matrix n n ℤ := T.submatrix id e.symm
  rw [← det_map_intCast Tsq]
  intro h0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let x7 : m → ZMod 7 := fun a => v (e (Sum.inl a))
  let y7 : d → ZMod 7 := fun j => v (e (Sum.inr (ed.symm j)))
  have hsum0 : W.mulVec x7 + Z0.mulVec y7 = 0 := by
    ext i
    have hi : ((Tsq.map (Int.cast : ℤ → ZMod 7)).mulVec v) i = 0 := congrFun hv0 i
    change (W.mulVec x7) i + (Z0.mulVec y7) i = 0
    rw [← hi]
    have hR : ((Tsq.map (Int.cast : ℤ → ZMod 7)).mulVec v) i =
        ∑ k : n, (Tsq i k : ZMod 7) * v k := rfl
    rw [hR, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h1 : (W.mulVec x7) i = ∑ a : m, (Tsq i (e (Sum.inl a)) : ZMod 7) * v (e (Sum.inl a)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hTa : Tsq i (e (Sum.inl a)) = T i (Sum.inl a) := by
        simp only [Tsq, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
      rw [hTa, hTW i a]
    have h2 : (Z0.mulVec y7) i = ∑ b : Fin 2, (Tsq i (e (Sum.inr b)) : ZMod 7) * v (e (Sum.inr b)) := by
      change ∑ j : d, Z0 i j * y7 j = _
      rw [← Equiv.sum_comp ed]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hTb : Tsq i (e (Sum.inr b)) = T i (Sum.inr b) := by
        simp only [Tsq, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
      have hy : y7 (ed b) = v (e (Sum.inr b)) := by simp only [y7, Equiv.symm_apply_apply]
      rw [hTb, hTZ i b, hy]
    rw [h1, h2]
  obtain ⟨hx0, hy0⟩ := hinj x7 y7 hsum0
  apply hv_ne
  ext k
  rw [← e.apply_symm_apply k]
  cases e.symm k with
  | inl a => exact congrFun hx0 a
  | inr b =>
    have hb := congrFun hy0 (ed b)
    simpa [y7] using hb

/-- **Structural Factorization Theorem (`r = 13`):**
For every `QuotientSystem Q S` and every mod-7-nonsingular `13 × 13` pivot `P : Fin 13 → Fin 42`,
there exist a fixed symmetric `2 × 2` integer Gram matrix `Q₂` with `chi7 Q₂.det = 1` (hence
anisotropic mod 7) and integer coordinate vectors `ξ : Fin 42 → Fin 2 → ℤ` such that for ALL
`x, y : Fin 42` **exactly over `ℤ`**:
  `4 * M_P.det * J49 S P x y = ξ x ⬝ᵥ Q₂ *ᵥ ξ y`,
  `4 * M_P.det * schurEntry S P x y = 7 * (ξ x ⬝ᵥ Q₂ *ᵥ ξ y)`.

This single exact factorization simultaneously implies unconditional diagonal/pair/linear
`Val7_Odd` (Note 80 §2.4) and `Rank2_49` (Note 80 §2.3). -/
theorem exists_anisotropic_gram2_factorization {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0) :
    ∃ (Q₂ : Matrix (Fin 2) (Fin 2) ℤ) (ξ : Fin 42 → Fin 2 → ℤ),
      Q₂.IsSymm ∧
      chi7 (Q₂.map (Int.cast : ℤ → ZMod 7)).det = 1 ∧
      ((Q₂ 0 0 * Q₂ 1 1 - Q₂ 0 1 * Q₂ 0 1) % 7 = 1 ∨
       (Q₂ 0 0 * Q₂ 1 1 - Q₂ 0 1 * Q₂ 0 1) % 7 = 2 ∨
       (Q₂ 0 0 * Q₂ 1 1 - Q₂ 0 1 * Q₂ 0 1) % 7 = 4) ∧
      (∀ x y : Fin 42,
        4 * ((MsSMat S).submatrix P P).det * J49 S P x y = ξ x ⬝ᵥ Q₂.mulVec (ξ y)) ∧
      (∀ x y : Fin 42,
        4 * ((MsSMat S).submatrix P P).det * schurEntry S P x y = 7 * (ξ x ⬝ᵥ Q₂.mulVec (ξ y))) := by
  classical
  have hr13 : rankMod7 (MsSMat S) = 13 := rankMod7_eq_13_of_pivot13 h P hP_det
  let sys := mkRank22System h
  have hk2 : sys.k = 2 := by have := sys.hk_eq; omega
  have hAdet49 : sys.A.det = 49 := by rw [sys.hA_det, hk2]; norm_num
  have hMs_sym : ∀ a b, MsSMat S a b = MsSMat S b a := fun a b => by
    have := congrFun (congrFun (MsSMat_isSymm h).eq b) a
    simpa [Matrix.transpose_apply] using this
  let MP : Matrix (Fin 13) (Fin 13) ℤ := (MsSMat S).submatrix P P
  let MP7 : Matrix (Fin 13) (Fin 13) (ZMod 7) := MP.map (Int.cast : ℤ → ZMod 7)
  have hMP_sym : MP.IsSymm := by ext i j; exact hMs_sym (P j) (P i)
  have hMP_adj_sym : MP.adjugate.IsSymm := by
    rw [Matrix.IsSymm, Matrix.adjugate_transpose, hMP_sym.eq]
  have hMP_det_mod7 : (MP.det : ZMod 7) ≠ 0 := by
    rw [← det_map_intCast MP]; exact hP_det
  have hMP_det_ne : MP.det ≠ 0 := fun h0 => hMP_det_mod7 (by rw [h0, Int.cast_zero])
  -- 1. Build `L_int = sys.R * V4Matᵀ` with `L_intᵀ * sys.A * L_int = diag(64 I_7, 4 MsSMat S)`.
  let L_int : Matrix (Fin 22) Ix ℤ := sys.R * V4Matᵀ
  have hL_gram : L_intᵀ * sys.A * L_int =
      Matrix.fromBlocks ((64 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)) 0 0 ((4 : ℤ) • MsSMat S) := by
    calc
      L_intᵀ * sys.A * L_int = V4Mat * (sys.Rᵀ * sys.A * sys.R) * V4Matᵀ := by
        simp only [L_int, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = V4Mat * Mp_sys S * V4Matᵀ := by rw [← sys.hM_eq]
      _ = Matrix.fromBlocks ((64 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)) 0 0 ((4 : ℤ) • MsSMat S) :=
        V4Mat_mul_Mp_mul_transpose S
  let idx20 : Fin 7 ⊕ Fin 13 → Ix := Sum.elim Sum.inl (fun j => Sum.inr (P j))
  let W20 : Matrix (Fin 22) (Fin 7 ⊕ Fin 13) ℤ := L_int.submatrix id idx20
  let G20 : Matrix (Fin 7 ⊕ Fin 13) (Fin 7 ⊕ Fin 13) ℤ :=
    Matrix.fromBlocks ((64 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)) 0 0 ((4 : ℤ) • MP)
  have hW20_gram : W20ᵀ * sys.A * W20 = G20 := by
    have hsub : W20ᵀ * sys.A * W20 = (L_intᵀ * sys.A * L_int).submatrix idx20 idx20 := by
      ext x y
      simp only [W20, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
    rw [hsub, hL_gram]
    ext x y
    cases x <;> cases y <;>
      simp only [Matrix.submatrix_apply, idx20, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.zero_apply, G20, MP]
  have hG20_det : G20.det = 64 ^ 7 * 4 ^ 13 * MP.det := by
    rw [show G20 = Matrix.fromBlocks ((64 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)) 0 0 ((4 : ℤ) • MP) from rfl,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, Matrix.det_smul,
      Fintype.card_fin, Fintype.card_fin]
    ring
  have hG20_det_mod7 : (G20.det : ZMod 7) ≠ 0 := by
    rw [hG20_det, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow]
    have h64 : ((64 : ℤ) : ZMod 7) ^ 7 * ((4 : ℤ) : ZMod 7) ^ 13 = 4 := by decide
    rw [h64]
    exact mul_ne_zero (by decide : (4 : ZMod 7) ≠ 0) hMP_det_mod7
  have hG20_det_ne : G20.det ≠ 0 := fun h0 => hG20_det_mod7 (by rw [h0, Int.cast_zero])
  -- 2. Saturated `ℤ`-orthogonal complement `K = ker_ℤ(W20ᵀ * sys.A)` has rank 2 over `ℤ`.
  let φ : (Fin 22 → ℤ) →ₗ[ℤ] (Fin 7 ⊕ Fin 13 → ℤ) := Matrix.mulVecLin (W20ᵀ * sys.A)
  let K : Submodule ℤ (Fin 22 → ℤ) := LinearMap.ker φ
  obtain ⟨d, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin 22)) K
  let Z0 : Matrix (Fin 22) (Fin d) ℤ := Matrix.of fun i j => (b j : Fin 22 → ℤ) i
  have hZ0_mulVec : ∀ c : Fin d → ℤ, Z0.mulVec c = (b.equivFun.symm c : Fin 22 → ℤ) := by
    intro c
    have h1 : b.equivFun.symm c = ∑ j : Fin d, c j • b j := by
      simp [Module.Basis.equivFun_symm_apply]
    ext i
    rw [h1, Submodule.coe_sum]
    simp only [Z0, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hZ0_orth : W20ᵀ * sys.A * Z0 = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
    have hcol : Z0.mulVec (Pi.single j 1) = (b j : Fin 22 → ℤ) := by
      ext i; simp [Z0, Matrix.mulVec_single]
    rw [hcol]
    exact (b j).2
  -- Show `ψ7 : (Fin 7 ⊕ Fin 13 → ZMod 7) × (Fin d → ZMod 7) →ₗ[ZMod 7] (Fin 22 → ZMod 7)` is bijective.
  let f7 : ℤ →+* ZMod 7 := Int.castRingHom (ZMod 7)
  let W20_7 : Matrix (Fin 22) (Fin 7 ⊕ Fin 13) (ZMod 7) := W20.map f7
  let Z0_7 : Matrix (Fin 22) (Fin d) (ZMod 7) := Z0.map f7
  let G20_7 : Matrix (Fin 7 ⊕ Fin 13) (Fin 7 ⊕ Fin 13) (ZMod 7) := G20.map f7
  have hG20_7_det : G20_7.det ≠ 0 := by
    rw [det_map_hom f7 G20]; exact hG20_det_mod7
  let φ7 : (Fin 22 → ZMod 7) →ₗ[ZMod 7] (Fin 7 ⊕ Fin 13 → ZMod 7) :=
    Matrix.mulVecLin ((W20ᵀ * sys.A).map f7)
  have hφ7_W20 : ∀ x : Fin 7 ⊕ Fin 13 → ZMod 7, φ7 (W20_7.mulVec x) = G20_7.mulVec x := by
    intro x
    change ((W20ᵀ * sys.A).map f7).mulVec (W20_7.mulVec x) = G20_7.mulVec x
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hW20_gram]
  have hφ7_Z0 : ∀ y : Fin d → ZMod 7, φ7 (Z0_7.mulVec y) = 0 := by
    intro y
    change ((W20ᵀ * sys.A).map f7).mulVec (Z0_7.mulVec y) = 0
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hZ0_orth, map_hom_zero, Matrix.zero_mulVec]
  let ψ7 : (Fin 7 ⊕ Fin 13 → ZMod 7) × (Fin d → ZMod 7) →ₗ[ZMod 7] (Fin 22 → ZMod 7) :=
    { toFun := fun p => W20_7.mulVec p.1 + Z0_7.mulVec p.2
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]; abel
      map_smul' := fun c p => by simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul,
        RingHom.id_apply, smul_add] }
  have hψ7_inj : Function.Injective ψ7 := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    have hφ0 : φ7 (W20_7.mulVec x + Z0_7.mulVec y) = 0 := by
      change φ7 (ψ7 (x, y)) = 0; rw [hxy, map_zero]
    rw [map_add, hφ7_W20, hφ7_Z0, add_zero] at hφ0
    have hx0 : x = 0 := by
      by_contra hne
      exact hG20_7_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hne, hφ0⟩)
    subst hx0
    have hyZ : Z0_7.mulVec y = 0 := by
      change W20_7.mulVec 0 + Z0_7.mulVec y = 0 at hxy
      simpa [Matrix.mulVec_zero] using hxy
    -- Saturation of `K`: `Z0 *ᵥ y_int ≡ 0 (mod 7)` implies `7 ∣ y_int`, hence `y = 0`.
    let yInt : Fin d → ℤ := fun j => (y j).val
    have hdiv7 : ∀ i : Fin 22, (7 : ℤ) ∣ (Z0.mulVec yInt) i := fun i => by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      have hi : (Z0_7.mulVec y) i = 0 := congrFun hyZ i
      rw [← hi]
      simp only [Z0_7, f7, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
        Int.coe_castRingHom, yInt, Int.cast_natCast, ZMod.natCast_zmod_val]
    choose w hw using hdiv7
    have hw_eq : Z0.mulVec yInt = (7 : ℤ) • w := by ext i; exact hw i
    have hw_K : w ∈ K := by
      rw [LinearMap.mem_ker]
      have h7φ : (7 : ℤ) • φ w = 0 := by
        rw [← map_smul, ← hw_eq, hZ0_mulVec]
        exact (b.equivFun.symm yInt).2
      ext a
      have ha := congrFun h7φ a
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
      exact (mul_eq_zero.mp ha).resolve_left (by decide : (7 : ℤ) ≠ 0)
    let y' : Fin d → ℤ := b.equivFun ⟨w, hw_K⟩
    have hZ_eq : b.equivFun.symm yInt = b.equivFun.symm ((7 : ℤ) • y') := by
      apply Subtype.ext
      rw [← hZ0_mulVec, hw_eq, map_smul, Submodule.coe_smul_of_tower]
      congr 1
      exact (congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨w, hw_K⟩)).symm
    have hyInt_eq : yInt = (7 : ℤ) • y' := b.equivFun.symm.injective hZ_eq
    have hy0 : y = 0 := by
      ext j
      have hj := congrFun hyInt_eq j
      have hcast : ((yInt j : ℤ) : ZMod 7) = 0 := by
        rw [hj, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
        have h7z : ((7 : ℤ) : ZMod 7) = 0 := by decide
        rw [h7z, zero_mul]
      simpa [yInt] using hcast
    exact Prod.ext rfl hy0
  have hψ7_surj : Function.Surjective ψ7 := by
    intro u7
    let u : Fin 22 → ℤ := fun i => (u7 i).val
    let xInt : Fin 7 ⊕ Fin 13 → ℤ := G20.adjugate.mulVec (φ u)
    let rem : Fin 22 → ℤ := G20.det • u - W20.mulVec xInt
    have hrem_K : rem ∈ K := by
      rw [LinearMap.mem_ker]
      change φ (G20.det • u - W20.mulVec xInt) = 0
      rw [map_sub, map_smul]
      have hφW : φ (W20.mulVec xInt) = G20.det • φ u := by
        change (W20ᵀ * sys.A).mulVec (W20.mulVec (G20.adjugate.mulVec (φ u))) = _
        rw [Matrix.mulVec_mulVec, hW20_gram, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hφW, sub_self]
    let yInt : Fin d → ℤ := b.equivFun ⟨rem, hrem_K⟩
    have hdecomp : G20.det • u = W20.mulVec xInt + Z0.mulVec yInt := by
      have hZy : Z0.mulVec yInt = rem := by
        rw [hZ0_mulVec]
        exact congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨rem, hrem_K⟩)
      rw [hZy]; simp [rem]
    let invG : ZMod 7 := (G20.det : ZMod 7)⁻¹
    refine ⟨(invG • (fun a => (xInt a : ZMod 7)), invG • (fun j => (yInt j : ZMod 7))), ?_⟩
    change W20_7.mulVec (invG • fun a => (xInt a : ZMod 7)) +
      Z0_7.mulVec (invG • fun j => (yInt j : ZMod 7)) = u7
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add]
    have hred : W20_7.mulVec (fun a => (xInt a : ZMod 7)) +
        Z0_7.mulVec (fun j => (yInt j : ZMod 7)) = (G20.det : ZMod 7) • u7 := by
      ext i
      have hi := congrArg (Int.cast : ℤ → ZMod 7) (congrFun hdecomp i)
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Int.cast_mul, Int.cast_add, u,
        Int.cast_natCast, ZMod.natCast_zmod_val] at hi
      have hsum : (W20_7.mulVec (fun a => (xInt a : ZMod 7)) +
          Z0_7.mulVec (fun j => (yInt j : ZMod 7))) i =
          ((W20.mulVec xInt) i : ZMod 7) + ((Z0.mulVec yInt) i : ZMod 7) := by
        simp only [Pi.add_apply, W20_7, Z0_7, f7, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Int.cast_sum, Int.cast_mul, Int.coe_castRingHom]
      rw [hsum, ← hi]; rfl
    rw [hred, smul_smul, inv_mul_cancel₀ hG20_det_mod7, one_smul]
  let eψ7 := LinearEquiv.ofBijective ψ7 ⟨hψ7_inj, hψ7_surj⟩
  have hd2 : d = 2 := by
    have hfr := eψ7.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun,
      Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hfr
    omega
  -- 3. Reindex `Z0` to `Z : Matrix (Fin 22) (Fin 2) ℤ`, form `T = [W20 | Z]`, deduce `G2 = 7 • Q₂`.
  let ed : Fin 2 ≃ Fin d := finCongr hd2.symm
  let Z : Matrix (Fin 22) (Fin 2) ℤ := Z0.submatrix id ed
  have hZ_orth : W20ᵀ * sys.A * Z = 0 := by
    ext i j
    have h1 := congrFun (congrFun hZ0_orth i) (ed j)
    simpa [Z, Matrix.mul_apply, Matrix.submatrix_apply] using h1
  let T : Matrix (Fin 22) ((Fin 7 ⊕ Fin 13) ⊕ Fin 2) ℤ :=
    Matrix.of fun i j => match j with
      | Sum.inl a => W20 i a
      | Sum.inr b => Z i b
  let G2 : Matrix (Fin 2) (Fin 2) ℤ := Zᵀ * sys.A * Z
  have hG2_sym : G2.IsSymm := by
    rw [Matrix.IsSymm, show G2 = Zᵀ * sys.A * Z from rfl, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, sys.hA_symm.eq, ← Matrix.mul_assoc]
  have hT_gram : Tᵀ * sys.A * T = Matrix.fromBlocks G20 0 0 G2 := by
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have h1 := congrFun (congrFun hW20_gram a) b
        simpa [T, Matrix.mul_apply, Matrix.transpose_apply] using h1
      | inr b =>
        have h1 := congrFun (congrFun hZ_orth a) b
        simpa [T, Matrix.mul_apply, Matrix.transpose_apply] using h1
    | inr a =>
      cases y with
      | inl b =>
        have h1 := congrFun (congrFun hZ_orth b) a
        have hsym : (Zᵀ * sys.A * W20) a b = (W20ᵀ * sys.A * Z) b a := by
          have htr : (Zᵀ * sys.A * W20)ᵀ = W20ᵀ * sys.A * Z := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              sys.hA_symm.eq, Matrix.mul_assoc]
          simpa [Matrix.transpose_apply] using congrFun (congrFun htr b) a
        rw [← hsym] at h1
        simpa [T, Matrix.mul_apply, Matrix.transpose_apply] using h1
      | inr b =>
        simp [T, G2, Matrix.mul_apply, Matrix.transpose_apply]
  -- `rankMod7(fromBlocks G20 0 0 G2) ≤ rankMod7(sys.A) = 20`, so `G2 ≡ 0 (mod 7)`.
  have hrank_A7 : Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (A7 sys))) = 20 := by
    have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range (Matrix.mulVecLin (A7 sys)))
    rw [Module.finrank_fin_fun] at hsum
    have hq : Module.finrank (ZMod 7) (DiscSpace sys) = sys.k := finrank_discSpace sys
    change Module.finrank (ZMod 7) (DiscSpace sys) +
      Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (A7 sys))) = 22 at hsum
    omega
  have hG2_mod7_zero : G2.map f7 = 0 := by
    have hT_map : (Tᵀ * sys.A * T).map f7 = Matrix.fromBlocks G20_7 0 0 (G2.map f7) := by
      rw [hT_gram]
      ext x y; cases x <;> cases y <;> simp [G20_7, f7]
    have hT_mul : (Tᵀ * sys.A * T).map f7 = (T.map f7)ᵀ * A7 sys * T.map f7 := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]; rfl
    have hle : Module.finrank (ZMod 7)
        (LinearMap.range (Matrix.mulVecLin (Matrix.fromBlocks G20_7 0 0 (G2.map f7)))) ≤ 20 := by
      rw [← hT_map, hT_mul, ← hrank_A7]
      exact (finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)
    rw [finrank_range_fromBlocks_diag G20_7 (G2.map f7) hG20_7_det, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at hle
    have hr0 : Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (G2.map f7))) = 0 := by
      omega
    have hbot : LinearMap.range (Matrix.mulVecLin (G2.map f7)) = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    ext i j
    have hmem : (G2.map f7).mulVec (Pi.single j 1) ∈ (⊥ : Submodule (ZMod 7) (Fin 2 → ZMod 7)) := by
      rw [← hbot]; exact ⟨Pi.single j 1, rfl⟩
    have hvec0 : (G2.map f7).mulVec (Pi.single j 1) = 0 :=
      (Submodule.mem_bot (ZMod 7)).mp hmem
    simpa [Matrix.mulVec_single] using congrFun hvec0 i
  have hG2_dvd : ∀ i j : Fin 2, (7 : ℤ) ∣ G2 i j := fun i j => by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    exact congrFun (congrFun hG2_mod7_zero i) j
  let Q₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => G2 i j / 7
  have hG2_eq : G2 = (7 : ℤ) • Q₂ := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Q₂, Matrix.of_apply]
    exact (Int.mul_ediv_cancel' (hG2_dvd i j)).symm
  have hQ2_sym : Q₂.IsSymm := by
    ext i j
    have hji := congrFun (congrFun hG2_sym.eq j) i
    simp only [Matrix.transpose_apply] at hji
    simp only [Q₂, Matrix.transpose_apply, Matrix.of_apply, hji]
  -- 4. Determinant congruence: `Tsq.det ^ 2 = G20.det * Q₂.det`, and `(Tsq.det : ZMod 7) ≠ 0`.
  let e22 : (Fin 7 ⊕ Fin 13) ⊕ Fin 2 ≃ Fin 22 :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 2))).trans finSumFinEquiv
  let Tsq : Matrix (Fin 22) (Fin 22) ℤ := T.submatrix id e22.symm
  have hTsq_det_eq : Tsq.det ^ 2 = G20.det * Q₂.det :=
    det_orth_split_fin2 sys.A T G20 Q₂ e22 hAdet49 (by rw [hT_gram, hG2_eq])
  have hTsq_det_mod7 : (Tsq.det : ZMod 7) ≠ 0 :=
    det_submatrix_ne_zero_of_split_inj W20_7 Z0_7 ed e22
      (fun x y hxy => by
        have hpair : (x, y) = (0, 0) := hψ7_inj (by change W20_7.mulVec x + Z0_7.mulVec y = _; rw [hxy]; exact (map_zero ψ7).symm)
        exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩)
      T (fun _ _ => rfl) (fun _ _ => rfl)
  have hchi_MP : chi7 MP7.det = 1 := r13_leg_pivot_qr7 h hr13 P hP_det
  have hchi_Q2 : chi7 (Q₂.map (Int.cast : ℤ → ZMod 7)).det = 1 := by
    have hmod := congrArg (Int.cast : ℤ → ZMod 7) hTsq_det_eq
    rw [Int.cast_pow, Int.cast_mul, hG20_det, Int.cast_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_pow] at hmod
    have h64 : ((64 : ℤ) : ZMod 7) ^ 7 * ((4 : ℤ) : ZMod 7) ^ 13 = 4 := by decide
    rw [h64, ← det_map_intCast MP, ← det_map_intCast Q₂] at hmod
    have hchi := congrArg chi7 hmod
    rw [sq, chi7_sq_of_ne_zero _ hTsq_det_mod7, chi7_mul, chi7_mul,
      show chi7 4 = 1 by decide, hchi_MP, one_mul, one_mul] at hchi
    exact hchi.symm
  have hQ2_det_val : Q₂.det = Q₂ 0 0 * Q₂ 1 1 - Q₂ 0 1 * Q₂ 0 1 := by
    rw [Matrix.det_fin_two]
    have h10 : Q₂ 1 0 = Q₂ 0 1 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hQ2_sym.eq 0) 1
    rw [h10]
  have hQ2_qr : (Q₂ 0 0 * Q₂ 1 1 - Q₂ 0 1 * Q₂ 0 1) % 7 = 1 ∨
      (Q₂ 0 0 * Q₂ 1 1 - Q₂ 0 1 * Q₂ 0 1) % 7 = 2 ∨
      (Q₂ 0 0 * Q₂ 1 1 - Q₂ 0 1 * Q₂ 0 1) % 7 = 4 := by
    rw [← hQ2_det_val]
    apply int_emod7_qr_of_chi7_eq_one
    rwa [← det_map_intCast Q₂]
  -- 5. Exact Schur vectors `v x ∈ K` and coordinates `ξ x : Fin 2 → ℤ`.
  let col42 : Fin 42 → (Fin 22 → ℤ) := fun x i => L_int i (Sum.inr x)
  let col7 : Fin 7 → (Fin 22 → ℤ) := fun k i => L_int i (Sum.inl k)
  have hdot_col_col : ∀ a b : Fin 42, col42 a ⬝ᵥ sys.A.mulVec (col42 b) = 4 * MsSMat S a b := by
    intro a b
    have h1 := congrFun (congrFun hL_gram (Sum.inr a)) (Sum.inr b)
    have hL : (L_intᵀ * sys.A * L_int) (Sum.inr a) (Sum.inr b) =
        col42 a ⬝ᵥ sys.A.mulVec (col42 b) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, col42,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hL] at h1
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul] at h1
    exact h1
  have hdot_col7_col42 : ∀ (k : Fin 7) (b : Fin 42), col7 k ⬝ᵥ sys.A.mulVec (col42 b) = 0 := by
    intro k b
    have h1 := congrFun (congrFun hL_gram (Sum.inl k)) (Sum.inr b)
    have hL : (L_intᵀ * sys.A * L_int) (Sum.inl k) (Sum.inr b) =
        col7 k ⬝ᵥ sys.A.mulVec (col42 b) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, col7, col42,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hL] at h1
    simpa [Matrix.fromBlocks_apply₁₂] using h1
  let v : Fin 42 → (Fin 22 → ℤ) := fun x =>
    MP.det • col42 x -
      ∑ i : Fin 13, (MP.adjugate.mulVec (fun j => MsSMat S (P j) x) i) • col42 (P i)
  have hv_K : ∀ x : Fin 42, v x ∈ K := by
    intro x
    rw [LinearMap.mem_ker]
    ext a
    have hφ_entry : ∀ (w : Fin 22 → ℤ),
        (φ w) a = (fun i => W20 i a) ⬝ᵥ sys.A.mulVec w := by
      intro w
      change ((W20ᵀ * sys.A).mulVec w) a = _
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hφ_entry (v x)]
    cases a with
    | inl k =>
      have hcol : (fun i => W20 i (Sum.inl k)) = col7 k := rfl
      rw [hcol]
      simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum, dotProduct_sub,
        dotProduct_smul, dotProduct_sum, smul_eq_mul, hdot_col7_col42, mul_zero,
        Finset.sum_const_zero, sub_zero]
      rfl
    | inr r =>
      have hcol : (fun i => W20 i (Sum.inr r)) = col42 (P r) := rfl
      rw [hcol]
      simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum, dotProduct_sub,
        dotProduct_smul, dotProduct_sum, smul_eq_mul, hdot_col_col]
      have hsum : ∑ i : Fin 13,
          (MP.adjugate.mulVec (fun j => MsSMat S (P j) x) i) * (4 * MsSMat S (P r) (P i)) =
          4 * (MP.det * MsSMat S (P r) x) := by
        have h1 : (MP.mulVec (MP.adjugate.mulVec (fun j => MsSMat S (P j) x))) r =
            MP.det * MsSMat S (P r) x := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
          rfl
        rw [← h1, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by
          change (MP.adjugate.mulVec (fun j => MsSMat S (P j) x) i) * (4 * MsSMat S (P r) (P i)) =
            4 * (MsSMat S (P r) (P i) * (MP.adjugate.mulVec (fun j => MsSMat S (P j) x) i))
          ring
      rw [hsum]
      change MP.det * (4 * MsSMat S (P r) x) - 4 * (MP.det * MsSMat S (P r) x) = 0
      ring
  let ξ : Fin 42 → Fin 2 → ℤ := fun x i => b.equivFun ⟨v x, hv_K x⟩ (ed i)
  have hv_eq_Z : ∀ x : Fin 42, v x = Z.mulVec (ξ x) := by
    intro x
    have h1 : Z.mulVec (ξ x) = Z0.mulVec (b.equivFun ⟨v x, hv_K x⟩) := by
      ext i
      simp only [Z, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, ξ]
      exact Equiv.sum_comp ed (fun j => Z0 i j * b.equivFun ⟨v x, hv_K x⟩ j)
    rw [h1, hZ0_mulVec]
    exact (congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨v x, hv_K x⟩)).symm
  have hAsym_dot : ∀ u₁ u₂ : Fin 22 → ℤ, u₁ ⬝ᵥ sys.A.mulVec u₂ = u₂ ⬝ᵥ sys.A.mulVec u₁ := by
    intro u₁ u₂
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, sys.hA_symm.eq]
  have hv_orth_P : ∀ (x : Fin 42) (r : Fin 13), v x ⬝ᵥ sys.A.mulVec (col42 (P r)) = 0 := by
    intro x r
    rw [hAsym_dot]
    have h0 := congrFun (hv_K x) (Sum.inr r)
    have hφ_r : (φ (v x)) (Sum.inr r) = col42 (P r) ⬝ᵥ sys.A.mulVec (v x) := by
      change ((W20ᵀ * sys.A).mulVec (v x)) (Sum.inr r) = _
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by
        change W20 a (Sum.inr r) * sys.A a s * v x s = col42 (P r) a * (sys.A a s * v x s)
        exact mul_assoc _ _ _
    rw [← hφ_r]
    exact h0
  have hv_dot_schur : ∀ x y : Fin 42,
      v x ⬝ᵥ sys.A.mulVec (v y) = 4 * MP.det * schurEntry S P x y := by
    intro x y
    have h1 : v x ⬝ᵥ sys.A.mulVec (v y) = MP.det * (v x ⬝ᵥ sys.A.mulVec (col42 y)) := by
      conv_lhs =>
        rw [show v y = MP.det • col42 y -
          ∑ i : Fin 13, (MP.adjugate.mulVec (fun j => MsSMat S (P j) y) i) • col42 (P i) from rfl]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum, dotProduct_sub,
        dotProduct_smul, dotProduct_sum, smul_eq_mul, hv_orth_P, mul_zero,
        Finset.sum_const_zero, sub_zero]
    rw [h1, hAsym_dot (v x) (col42 y)]
    conv_lhs =>
      rw [show v x = MP.det • col42 x -
        ∑ i : Fin 13, (MP.adjugate.mulVec (fun j => MsSMat S (P j) x) i) • col42 (P i) from rfl]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum, dotProduct_sub,
      dotProduct_smul, dotProduct_sum, smul_eq_mul, hdot_col_col]
    have hsum : ∑ i : Fin 13,
        (MP.adjugate.mulVec (fun j => MsSMat S (P j) x) i) * (4 * MsSMat S y (P i)) =
        4 * ((fun i => MsSMat S (P i) x) ⬝ᵥ MP.adjugate.mulVec (fun j => MsSMat S (P j) y)) := by
      have hdot_sym : (MP.adjugate.mulVec (fun j => MsSMat S (P j) x)) ⬝ᵥ
          (fun i => MsSMat S (P i) y) =
          (fun i => MsSMat S (P i) x) ⬝ᵥ MP.adjugate.mulVec (fun j => MsSMat S (P j) y) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hMP_adj_sym.eq,
          dotProduct_comm]
      rw [← hdot_sym, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hMs_sym y (P i)]; ring
    rw [hsum, hMs_sym y x]
    unfold schurEntry
    ring
  have hv_dot_Q2 : ∀ x y : Fin 42,
      v x ⬝ᵥ sys.A.mulVec (v y) = 7 * (ξ x ⬝ᵥ Q₂.mulVec (ξ y)) := by
    intro x y
    calc
      v x ⬝ᵥ sys.A.mulVec (v y) = Z.mulVec (ξ x) ⬝ᵥ sys.A.mulVec (Z.mulVec (ξ y)) := by
        rw [hv_eq_Z x, hv_eq_Z y]
      _ = ξ x ⬝ᵥ (Zᵀ * sys.A * Z).mulVec (ξ y) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec (ξ x) Zᵀ, Matrix.vecMul_transpose]
      _ = ξ x ⬝ᵥ ((7 : ℤ) • Q₂).mulVec (ξ y) := by rw [← hG2_eq]
      _ = 7 * (ξ x ⬝ᵥ Q₂.mulVec (ξ y)) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hfac_schur : ∀ x y : Fin 42,
      4 * MP.det * schurEntry S P x y = 7 * (ξ x ⬝ᵥ Q₂.mulVec (ξ y)) := fun x y => by
    rw [← hv_dot_schur x y, hv_dot_Q2 x y]
  have hfac_J49 : ∀ x y : Fin 42,
      4 * MP.det * J49 S P x y = ξ x ⬝ᵥ Q₂.mulVec (ξ y) := fun x y => by
    have h7 : 7 * J49 S P x y = schurEntry S P x y :=
      Int.mul_ediv_cancel' (schurEntry_dvd_seven h P hP_det x y)
    apply mul_left_cancel₀ (by decide : (7 : ℤ) ≠ 0)
    calc
      7 * (4 * MP.det * J49 S P x y) = 4 * MP.det * (7 * J49 S P x y) := by ring
      _ = 4 * MP.det * schurEntry S P x y := by rw [h7]
      _ = 7 * (ξ x ⬝ᵥ Q₂.mulVec (ξ y)) := hfac_schur x y
  exact ⟨Q₂, ξ, hQ2_sym, hchi_Q2, hQ2_qr, hfac_J49, hfac_schur⟩

/-- Helper: full odd-valuation property of `7 * (a x² + 2 b x y + c y²)` for an anisotropic form
`ac - b² ∈ {1, 2, 4} (mod 7)` at every even power `7^(2*k)`. -/
private lemma val7_odd_pow_of_qr7 {a b c : ℤ}
    (hdet : (a * c - b * b) % 7 = 1 ∨ (a * c - b * b) % 7 = 2 ∨ (a * c - b * b) % 7 = 4) :
    ∀ (k : ℕ) (x y : ℤ),
      ((7 : ℤ) ^ (2 * k)) ∣ 7 * (a * x * x + 2 * b * x * y + c * y * y) →
      ((7 : ℤ) ^ (2 * k + 1)) ∣ 7 * (a * x * x + 2 * b * x * y + c * y * y)
  | 0, x, y, _ => ⟨a * x * x + 2 * b * x * y + c * y * y, by simp⟩
  | k + 1, x, y, hdvd => by
    have h49 : (49 : ℤ) ∣ 7 * (a * x * x + 2 * b * x * y + c * y * y) :=
      dvd_trans ⟨(7 : ℤ) ^ (2 * k), by
        have hpow : 2 * (k + 1) = 2 + 2 * k := by omega
        rw [hpow, pow_add]; norm_num⟩ hdvd
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, _⟩ := val7_odd_mod343 a b c x y hdet h49
    have hscale : 7 * (a * (7 * x') * (7 * x') + 2 * b * (7 * x') * (7 * y') +
        c * (7 * y') * (7 * y')) =
        49 * (7 * (a * x' * x' + 2 * b * x' * y' + c * y' * y')) := by ring
    rw [hscale] at hdvd ⊢
    have hdvd' : ((7 : ℤ) ^ (2 * k)) ∣ 7 * (a * x' * x' + 2 * b * x' * y' + c * y' * y') := by
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨t, ?_⟩
      apply mul_left_cancel₀ (by decide : (49 : ℤ) ≠ 0)
      calc
        49 * (7 * (a * x' * x' + 2 * b * x' * y' + c * y' * y')) = 7 ^ (2 * (k + 1)) * t := ht
        _ = 49 * (7 ^ (2 * k) * t) := by
          have hpow : 2 * (k + 1) = 2 + 2 * k := by omega
          rw [hpow, pow_add]; ring
    obtain ⟨u, hu⟩ := val7_odd_pow_of_qr7 hdet k x' y' hdvd'
    refine ⟨u, ?_⟩
    rw [hu]
    have hpow : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
    rw [hpow, pow_add]
    ring

/-- **M9 Subcase (1) General Theorem (Full `Val7_Odd` at all even powers, arbitrary linear
combination `c : Fin 42 → ℤ`, NO `det ≠ 0` hypothesis):**
For every `QuotientSystem Q S`, every mod-7-nonsingular `13 × 13` pivot `P`, every integer weight
vector `c : Fin 42 → ℤ`, and every `k : ℕ`, if `7^(2k)` divides
`∑ x, ∑ y, c x * c y * schurEntry S P x y`, then `7^(2k+1)` divides it. -/
theorem r13_schur_val7_odd_pow {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (c : Fin 42 → ℤ) (k : ℕ)
    (hq : ((7 : ℤ) ^ (2 * k)) ∣ ∑ x : Fin 42, ∑ y : Fin 42, c x * c y * schurEntry S P x y) :
    ((7 : ℤ) ^ (2 * k + 1)) ∣ ∑ x : Fin 42, ∑ y : Fin 42, c x * c y * schurEntry S P x y := by
  obtain ⟨Q₂, ξ, hQ2_sym, _, hQ2_qr, _, hfac_schur⟩ :=
    exists_anisotropic_gram2_factorization h P hP_det
  let MP := (MsSMat S).submatrix P P
  let u : Fin 2 → ℤ := ∑ x : Fin 42, c x • ξ x
  have hQ2_10 : Q₂ 1 0 = Q₂ 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hQ2_sym.eq 0) 1
  have hcomb : 4 * MP.det * (∑ x : Fin 42, ∑ y : Fin 42, c x * c y * schurEntry S P x y) =
      7 * (Q₂ 0 0 * u 0 * u 0 + 2 * Q₂ 0 1 * u 0 * u 1 + Q₂ 1 1 * u 1 * u 1) := by
    have h1 : 4 * MP.det * (∑ x : Fin 42, ∑ y : Fin 42, c x * c y * schurEntry S P x y) =
        7 * (u ⬝ᵥ Q₂.mulVec u) := by
      calc
        4 * MP.det * (∑ x : Fin 42, ∑ y : Fin 42, c x * c y * schurEntry S P x y)
            = ∑ x : Fin 42, ∑ y : Fin 42, c x * c y * (4 * MP.det * schurEntry S P x y) := by
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ x : Fin 42, ∑ y : Fin 42, c x * c y * (7 * (ξ x ⬝ᵥ Q₂.mulVec (ξ y))) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
                rw [hfac_schur x y]
        _ = 7 * ∑ x : Fin 42, c x * (ξ x ⬝ᵥ ∑ y : Fin 42, c y • Q₂.mulVec (ξ y)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [dotProduct_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [dotProduct_smul, smul_eq_mul]; ring
        _ = 7 * (u ⬝ᵥ Q₂.mulVec u) := by
              congr 1
              simp only [u, Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, smul_dotProduct,
                smul_eq_mul]
    rw [h1]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hQ2_10]
    ring
  have h4MP_mod7 : ((4 * MP.det : ℤ) : ZMod 7) ≠ 0 := by
    rw [Int.cast_mul, ← det_map_intCast MP]
    exact mul_ne_zero (by decide : ((4 : ℤ) : ZMod 7) ≠ 0) hP_det
  have hscaled : ((7 : ℤ) ^ (2 * k)) ∣
      7 * (Q₂ 0 0 * u 0 * u 0 + 2 * Q₂ 0 1 * u 0 * u 1 + Q₂ 1 1 * u 1 * u 1) := by
    rw [← hcomb]
    exact dvd_mul_of_dvd_right hq (4 * MP.det)
  have hodd := val7_odd_pow_of_qr7 hQ2_qr k (u 0) (u 1) hscaled
  rw [← hcomb] at hodd
  exact dvd_pow_seven_of_mul_coprime h4MP_mod7 hodd

/-- **M9 Subcase (1) Linear Combination `Val7_Odd` (`49 ∣ → 343 ∣`, NO `det ≠ 0` hypothesis):** -/
theorem r13_schur_val7_odd_linear_mod343 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (c : Fin 42 → ℤ)
    (hq : (49 : ℤ) ∣ ∑ x : Fin 42, ∑ y : Fin 42, c x * c y * schurEntry S P x y) :
    (343 : ℤ) ∣ ∑ x : Fin 42, ∑ y : Fin 42, c x * c y * schurEntry S P x y := by
  simpa using r13_schur_val7_odd_pow h P hP_det c 1 (by simpa using hq)

/-- **M9 Subcase (1) Diagonal `Val7_Odd` (Note 80 §2.4):**
Unconditionally at `r = 13`, for EVERY `o : Fin 42`,
`49 ∣ schurEntry S P o o → 343 ∣ schurEntry S P o o`. -/
theorem r13_schur_val7_odd_diag_mod343 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (o : Fin 42) (hq : (49 : ℤ) ∣ schurEntry S P o o) :
    (343 : ℤ) ∣ schurEntry S P o o := by
  let c : Fin 42 → ℤ := Pi.single o 1
  have hsum : ∑ x : Fin 42, ∑ y : Fin 42, c x * c y * schurEntry S P x y = schurEntry S P o o := by
    rw [Finset.sum_eq_single o]
    · rw [Finset.sum_eq_single o]
      · simp [c]
      · intro y _ hy; simp [c, Pi.single_eq_of_ne hy]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [c, Pi.single_eq_of_ne hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [← hsum] at hq ⊢
  exact r13_schur_val7_odd_linear_mod343 h P hP_det c hq

/-- **M9 Subcase (1) Unconditional Pair `Val7_Odd` (Note 80 §2.4, works for BOTH degenerate and
nondegenerate pairs `{o₁, o₂}`, NO `hdet_ne` assumption!):** -/
theorem r13_schur_val7_odd_pair_mod343 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (o₁ o₂ : Fin 42) (x y : ℤ)
    (hq : (49 : ℤ) ∣ 7 * (J49 S P o₁ o₁ * x * x + 2 * J49 S P o₁ o₂ * x * y +
      J49 S P o₂ o₂ * y * y)) :
    (343 : ℤ) ∣ 7 * (J49 S P o₁ o₁ * x * x + 2 * J49 S P o₁ o₂ * x * y +
      J49 S P o₂ o₂ * y * y) := by
  let c : Fin 42 → ℤ := x • Pi.single o₁ 1 + y • Pi.single o₂ 1
  have h7J : ∀ a b : Fin 42, 7 * J49 S P a b = schurEntry S P a b := fun a b =>
    Int.mul_ediv_cancel' (schurEntry_dvd_seven h P hP_det a b)
  have hsum : ∑ a : Fin 42, ∑ b : Fin 42, c a * c b * schurEntry S P a b =
      7 * (J49 S P o₁ o₁ * x * x + 2 * J49 S P o₁ o₂ * x * y + J49 S P o₂ o₂ * y * y) := by
    have hsplit : ∀ f : Fin 42 → ℤ,
        ∑ a : Fin 42, c a * f a = x * f o₁ + y * f o₂ := fun f => by
      simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single o₁]
        · simp
        · intro a _ ha; simp [Pi.single_eq_of_ne ha]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single o₂]
        · simp
        · intro a _ ha; simp [Pi.single_eq_of_ne ha]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hinner : ∀ a : Fin 42,
        ∑ b : Fin 42, c a * c b * schurEntry S P a b =
          c a * (x * schurEntry S P a o₁ + y * schurEntry S P a o₂) := fun a => by
      rw [← hsplit (fun b => schurEntry S P a b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hinner]
    rw [hsplit (fun a => x * schurEntry S P a o₁ + y * schurEntry S P a o₂),
      schurEntry_symm h P o₂ o₁, ← h7J o₁ o₁, ← h7J o₁ o₂, ← h7J o₂ o₂]
    ring
  rw [← hsum] at hq ⊢
  exact r13_schur_val7_odd_linear_mod343 h P hP_det c hq

/-- Helper: any `3 × 3` matrix over a field `K` factoring through `Fin 2` has determinant `0`. -/
private lemma det_fin3_eq_zero_of_factor_fin2 {K : Type*} [Field K]
    (A : Matrix (Fin 3) (Fin 2) K) (B : Matrix (Fin 2) (Fin 3) K) :
    (A * B).det = 0 := by
  by_contra hne
  have hunit : IsUnit (A * B).det := isUnit_iff_ne_zero.mpr hne
  have hsurj : LinearMap.range (Matrix.mulVecLin (A * B)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨(A * B)⁻¹.mulVec y, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (A * B) hunit,
      Matrix.one_mulVec]
  have hr3 : Module.finrank K (LinearMap.range (Matrix.mulVecLin (A * B))) = 3 := by
    rw [hsurj, finrank_top, Module.finrank_fin_fun]
  have hle : Module.finrank K (LinearMap.range (Matrix.mulVecLin (A * B))) ≤ 2 := by
    have h1 : LinearMap.range (Matrix.mulVecLin (A * B)) ≤ LinearMap.range (Matrix.mulVecLin A) := by
      rintro _ ⟨v, rfl⟩; exact ⟨B.mulVec v, by simp [Matrix.mulVec_mulVec]⟩
    have h2 : Module.finrank K (LinearMap.range (Matrix.mulVecLin A)) ≤ 2 := by
      have h3 := LinearMap.finrank_range_le (Matrix.mulVecLin A)
      rwa [Module.finrank_fin_fun] at h3
    exact (Submodule.finrank_mono h1).trans h2
  omega

/-- **M9 Subcase (2) (`Rank2_49` over `ℤ`):**
Every `3 × 3` minor (principal or non-principal) of `J49 S P` vanishes identically over `ℤ`. -/
theorem r13_rank2_49_minor3_zero_int {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (rIdx cIdx : Fin 3 → Fin 42) :
    (Matrix.of fun i j : Fin 3 => J49 S P (rIdx i) (cIdx j)).det = 0 := by
  obtain ⟨Q₂, ξ, _, _, _, hfac_J49, _⟩ := exists_anisotropic_gram2_factorization h P hP_det
  let MP := (MsSMat S).submatrix P P
  let M3 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => J49 S P (rIdx i) (cIdx j)
  let XR : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of fun i a => ξ (rIdx i) a
  let XC : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of fun j a => ξ (cIdx j) a
  have hfac : (4 * MP.det) • M3 = XR * (Q₂ * XCᵀ) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, M3, Matrix.of_apply]
    change 4 * ((MsSMat S).submatrix P P).det * J49 S P (rIdx i) (cIdx j) = _
    rw [hfac_J49 (rIdx i) (cIdx j)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, XR, XC, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
  let fQ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hfacQ : ((4 * MP.det : ℤ) : ℚ) • M3.map fQ = (XR.map fQ) * ((Q₂ * XCᵀ).map fQ) := by
    rw [← map_int_smul, hfac, Matrix.map_mul]
  have hdet0 : (((4 * MP.det : ℤ) : ℚ) • M3.map fQ).det = 0 := by
    rw [hfacQ]
    exact det_fin3_eq_zero_of_factor_fin2 (XR.map fQ) ((Q₂ * XCᵀ).map fQ)
  rw [Matrix.det_smul, Fintype.card_fin, det_map_hom fQ M3] at hdet0
  have hMP_det_ne : MP.det ≠ 0 := by
    intro h0
    have h1 := det_map_intCast MP
    rw [h0, Int.cast_zero] at h1
    exact hP_det h1
  have hc_ne : ((4 * MP.det : ℤ) : ℚ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Int.cast_ne_zero.mpr (mul_ne_zero (by decide) hMP_det_ne))
  have hM3Q : (M3.det : ℚ) = 0 := (mul_eq_zero.mp hdet0).resolve_left hc_ne
  exact Int.cast_injective hM3Q

/-- **M9 Subcase (2) (`Rank2_49` over `ZMod 7`, Note 80 §2.3):**
Every `3 × 3` minor of `J49 S P` vanishes over `ZMod 7`. -/
theorem r13_rank2_49_minor3_zero_mod7 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (rIdx cIdx : Fin 3 → Fin 42) :
    ((Matrix.of fun i j : Fin 3 => J49 S P (rIdx i) (cIdx j)).map (Int.cast : ℤ → ZMod 7)).det = 0 := by
  rw [det_map_intCast, r13_rank2_49_minor3_zero_int h P hP_det rIdx cIdx, Int.cast_zero]

/-- **M9 Subcase (2) (`Rank2_49` mod-7 remainder form, Note 80 §2.3):**
Every `3 × 3` principal minor of `J49 S P` on `{o₁, o₂, o₃}` satisfies `det % 7 = 0`. -/
theorem r13_rank2_49_minor3_emod7 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (o₁ o₂ o₃ : Fin 42) :
    (Matrix.of fun i j : Fin 3 => J49 S P (![o₁, o₂, o₃] i) (![o₁, o₂, o₃] j)).det % 7 = 0 := by
  rw [r13_rank2_49_minor3_zero_int h P hP_det ![o₁, o₂, o₃] ![o₁, o₂, o₃]]
  rfl

/-- **M9 Subcase (2) (`Rank2_49` matrix-rank form, Note 80 §2.3):**
`rankMod7 (Matrix.of (J49 S P)) ≤ 2`. -/
theorem r13_rank2_49_finrank_le_two {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0) :
    rankMod7 (Matrix.of (J49 S P)) ≤ 2 := by
  obtain ⟨Q₂, ξ, _, _, _, hfac_J49, _⟩ := exists_anisotropic_gram2_factorization h P hP_det
  let MP := (MsSMat S).submatrix P P
  let X42 : Matrix (Fin 42) (Fin 2) ℤ := Matrix.of fun x a => ξ x a
  have hfac : (4 * MP.det) • Matrix.of (J49 S P) = X42 * (Q₂ * X42ᵀ) := by
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    change 4 * ((MsSMat S).submatrix P P).det * J49 S P x y = _
    rw [hfac_J49 x y]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, X42, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
  let f7 : ℤ →+* ZMod 7 := Int.castRingHom (ZMod 7)
  have h4MP_ne : ((4 * MP.det : ℤ) : ZMod 7) ≠ 0 := by
    rw [Int.cast_mul, ← det_map_intCast MP]
    exact mul_ne_zero (by decide : ((4 : ℤ) : ZMod 7) ≠ 0) hP_det
  have hmap : ((4 * MP.det : ℤ) : ZMod 7) • (Matrix.of (J49 S P)).map f7 =
      (X42.map f7) * ((Q₂ * X42ᵀ).map f7) := by
    rw [← map_int_smul, hfac, Matrix.map_mul]
  have hrange_eq :
      LinearMap.range (Matrix.mulVecLin ((Matrix.of (J49 S P)).map f7)) =
        LinearMap.range (Matrix.mulVecLin (((4 * MP.det : ℤ) : ZMod 7) • (Matrix.of (J49 S P)).map f7)) := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨((4 * MP.det : ℤ) : ZMod 7)⁻¹ • v, ?_⟩
      rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ h4MP_ne, one_smul]
    · rintro ⟨v, rfl⟩
      exact ⟨((4 * MP.det : ℤ) : ZMod 7) • v, by rw [Matrix.mulVec_smul]⟩
  unfold rankMod7
  change Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin ((Matrix.of (J49 S P)).map f7))) ≤ 2
  rw [hrange_eq, hmap]
  have hle1 := finrank_range_mul_le_left (X42.map f7) ((Q₂ * X42ᵀ).map f7)
  have hle2 : Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (X42.map f7))) ≤ 2 := by
    have h3 := LinearMap.finrank_range_le (Matrix.mulVecLin (X42.map f7))
    rwa [Module.finrank_fin_fun] at h3
  exact hle1.trans hle2

end AnisotropicFactorizationAndRank2

/-! ## Section 4. Rank-12 Pivot Setting and `O(49)` Invariance (Note 80 §2.3 Case `r = 12`) -/

section Rank12Invariance

/-- Scaled integer Schur complement entry of `MsSMat S` with respect to a `12`-element pivot `P`:
`schurEntry12 S P x y = det(M_P) * M_sS(x, y) - c_xᵀ adj(M_P) c_y`. -/
def schurEntry12 (S : Fin 42 → Fin 42 → ℤ) (P : Fin 12 → Fin 42) (x y : Fin 42) : ℤ :=
  let MP := (MsSMat S).submatrix P P
  let cx : Fin 12 → ℤ := fun i => MsSMat S (P i) x
  let cy : Fin 12 → ℤ := fun i => MsSMat S (P i) y
  MP.det * MsSMat S x y - cx ⬝ᵥ MP.adjugate.mulVec cy

/-- Exact integer mod-49 Schur form entry at rank 12: `J49_12 S P x y = schurEntry12 S P x y / 7`. -/
def J49_12 (S : Fin 42 → Fin 42 → ℤ) (P : Fin 12 → Fin 42) (x y : Fin 42) : ℤ :=
  schurEntry12 S P x y / 7

/-- Extension of a 12-element pivot `P : Fin 12 → Fin 42` by a 13th pivot `p₁₃ : Fin 42`. -/
def extendPivot12 (P : Fin 12 → Fin 42) (p₁₃ : Fin 42) : Fin 13 → Fin 42 :=
  fun i => (Sum.elim P (fun _ : Fin 1 => p₁₃)) (finSumFinEquiv.symm i)

lemma schurEntry12_symm {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 12 → Fin 42) (x y : Fin 42) :
    schurEntry12 S P x y = schurEntry12 S P y x := by
  have hsym := MsSMat_isSymm h
  have hMs : ∀ a b, MsSMat S a b = MsSMat S b a := fun a b => by
    have := congrFun (congrFun hsym.eq b) a
    simpa [Matrix.transpose_apply] using this
  have hMP_sym : ((MsSMat S).submatrix P P).IsSymm := by
    ext i j; exact hMs (P j) (P i)
  have hadj_sym : ((MsSMat S).submatrix P P).adjugate.IsSymm := by
    rw [Matrix.IsSymm, Matrix.adjugate_transpose, hMP_sym.eq]
  dsimp only [schurEntry12]
  rw [hMs x y]
  congr 1
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hadj_sym.eq]

lemma J49_12_symm {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 12 → Fin 42) (x y : Fin 42) :
    J49_12 S P x y = J49_12 S P y x := by
  unfold J49_12; rw [schurEntry12_symm h P x y]

/-- Polymorphic cleared-denominator `1 × 1` block Schur determinant over `ℤ`. -/
private lemma det_fromBlocks_fin1_int {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℤ) (B : Matrix m (Fin 1) ℤ)
    (C : Matrix (Fin 1) m ℤ) (D : Matrix (Fin 1) (Fin 1) ℤ)
    (hA : A.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det = A.det * D 0 0 - (C * A.adjugate * B) 0 0 := by
  let fQ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hAQ_ne : (A.map fQ).det ≠ 0 := by
    rw [det_map_hom]; exact Int.cast_ne_zero.mpr hA
  have hblk : (Matrix.fromBlocks A B C D).map fQ =
      Matrix.fromBlocks (A.map fQ) (B.map fQ) (C.map fQ) (D.map fQ) := by
    ext x y; cases x <;> cases y <;> simp
  have hschur : ((Matrix.fromBlocks A B C D).map fQ).det =
      (A.map fQ).det * (D.map fQ - C.map fQ * (A.map fQ)⁻¹ * B.map fQ).det := by
    rw [hblk]
    exact det_fromBlocks_nonsing (A.map fQ) (B.map fQ) (C.map fQ) (D.map fQ) hAQ_ne
  rw [Matrix.det_fin_one, det_map_hom, det_map_hom] at hschur
  have hinvQ : (A.map fQ)⁻¹ = ((A.det : ℚ)⁻¹) • (A.adjugate.map fQ) := by
    rw [Matrix.inv_def, det_map_hom, Ring.inverse_eq_inv', adjugate_map_hom]; rfl
  rw [hinvQ] at hschur
  have hAd_ne : (A.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have hc : (A.det : ℚ) * (A.det : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hAd_ne
  have hQ : (((Matrix.fromBlocks A B C D).det : ℤ) : ℚ) =
      (((A.det * D 0 0 - (C * A.adjugate * B) 0 0 : ℤ) : ℚ)) := by
    have hmul : (C.map fQ * A.adjugate.map fQ * B.map fQ) 0 0 = ((C * A.adjugate * B) 0 0 : ℚ) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl
    have hD : (D.map fQ) 0 0 = (D 0 0 : ℚ) := rfl
    rw [show (((Matrix.fromBlocks A B C D).det : ℤ) : ℚ) =
        fQ (Matrix.fromBlocks A B C D).det from rfl, hschur]
    simp only [Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      mul_sub]
    rw [hD, hmul, show fQ A.det = (A.det : ℚ) from rfl, ← mul_assoc, hc, one_mul]
    simp only [Int.cast_sub, Int.cast_mul]
  exact Int.cast_injective hQ

/-- Exact determinant of the extended `13 × 13` pivot `extendPivot12 P p₁₃`:
`M_{P ∪ {p₁₃}}.det = schurEntry12 S P p₁₃ p₁₃`. -/
theorem det_extendPivot12 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 12 → Fin 42)
    (hP_det : ((MsSMat S).submatrix P P).det ≠ 0) (p₁₃ : Fin 42) :
    ((MsSMat S).submatrix (extendPivot12 P p₁₃) (extendPivot12 P p₁₃)).det =
      schurEntry12 S P p₁₃ p₁₃ := by
  have hMs_sym : ∀ a b, MsSMat S a b = MsSMat S b a := fun a b => by
    have := congrFun (congrFun (MsSMat_isSymm h).eq b) a
    simpa [Matrix.transpose_apply] using this
  let MP12 : Matrix (Fin 12) (Fin 12) ℤ := (MsSMat S).submatrix P P
  let B : Matrix (Fin 12) (Fin 1) ℤ := Matrix.of fun i _ => MsSMat S (P i) p₁₃
  let C : Matrix (Fin 1) (Fin 12) ℤ := Matrix.of fun _ j => MsSMat S p₁₃ (P j)
  let D : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => MsSMat S p₁₃ p₁₃
  have hsub : ((MsSMat S).submatrix (extendPivot12 P p₁₃) (extendPivot12 P p₁₃)).submatrix
      finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks MP12 B C D := by
    ext x y
    cases x <;> cases y <;> simp [extendPivot12, MP12, B, C, D]
  have hdet_eq : ((MsSMat S).submatrix (extendPivot12 P p₁₃) (extendPivot12 P p₁₃)).det =
      (Matrix.fromBlocks MP12 B C D).det := by
    rw [← hsub, Matrix.det_submatrix_equiv_self]
  rw [hdet_eq, det_fromBlocks_fin1_int MP12 B C D hP_det]
  unfold schurEntry12
  congr 1
  simp only [B, C, Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hMs_sym p₁₃ (P i)]; ring

/-- **Note 80 §2.3 Case `r = 12`, Step 1:** Any mod-7-nonsingular `12 × 12` principal pivot `P`
forces the global `F₇`-rank of `MsSMat S` to be `13` (since `12 ≤ rankMod7 ≤ 13` and `rankMod7` is
odd by `r13_of_quotientSystem`). -/
theorem r12_forces_global_rank13 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 12 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0) :
    rankMod7 (MsSMat S) = 13 := by
  let MP7 : Matrix (Fin 12) (Fin 12) (ZMod 7) :=
    ((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)
  have hunit : IsUnit MP7.det := isUnit_iff_ne_zero.mpr hP_det
  have hsurj : LinearMap.range (Matrix.mulVecLin MP7) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨MP7⁻¹.mulVec y, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MP7 hunit,
      Matrix.one_mulVec]
  have hr12 : rankMod7 ((MsSMat S).submatrix P P) = 12 := by
    unfold rankMod7
    change Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin MP7)) = 12
    rw [hsurj, finrank_top, Module.finrank_fin_fun]
  let E : Matrix (Fin 42) (Fin 12) (ZMod 7) := Matrix.of fun o i => if o = P i then 1 else 0
  have hMP7_sub : MP7 = ((MsSMat S).map (Int.cast : ℤ → ZMod 7)).submatrix P P := by ext i j; rfl
  have hsub : MP7 = Eᵀ * ((MsSMat S).map (Int.cast : ℤ → ZMod 7)) * E := by
    rw [hMP7_sub]
    simpa [E] using submatrix_eq_E_mul ((MsSMat S).map (Int.cast : ℤ → ZMod 7)) P
  have hle : rankMod7 ((MsSMat S).submatrix P P) ≤ rankMod7 (MsSMat S) := by
    unfold rankMod7
    change Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin MP7)) ≤ _
    rw [hsub]
    exact (finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)
  obtain ⟨⟨m, hm⟩, hup⟩ := r13_of_quotientSystem h
  omega

/-- **Note 80 §2.3 Case `r = 12`, Step 2 (Existence of the 13th pivot `p₁₃`):**
Every mod-7-nonsingular `12 × 12` pivot `P` extends to a mod-7-nonsingular `13 × 13` pivot
`extendPivot12 P p₁₃` for some `p₁₃ : Fin 42`. -/
theorem r12_exists_pivot13_extension {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 12 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0) :
    ∃ p₁₃ : Fin 42,
      (((MsSMat S).submatrix (extendPivot12 P p₁₃) (extendPivot12 P p₁₃)).map
        (Int.cast : ℤ → ZMod 7)).det ≠ 0 := by
  have hr13 : rankMod7 (MsSMat S) = 13 := r12_forces_global_rank13 h P hP_det
  have hMs_sym : ∀ a b, MsSMat S a b = MsSMat S b a := fun a b => by
    have := congrFun (congrFun (MsSMat_isSymm h).eq b) a
    simpa [Matrix.transpose_apply] using this
  let MP : Matrix (Fin 12) (Fin 12) ℤ := (MsSMat S).submatrix P P
  let f7 : ℤ →+* ZMod 7 := Int.castRingHom (ZMod 7)
  let MP7 : Matrix (Fin 12) (Fin 12) (ZMod 7) := MP.map f7
  let Ms7 : Matrix (Fin 42) (Fin 42) (ZMod 7) := (MsSMat S).map f7
  have hMP7_det : MP7.det ≠ 0 := by
    have heq : MP7 = ((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7) := by ext i j; rfl
    rwa [heq]
  have hMP_det_ne : MP.det ≠ 0 := fun h0 => by
    have h1 := det_map_hom f7 MP; rw [h0, map_zero] at h1; exact hMP7_det h1
  -- First, some Schur entry `schurEntry12 S P x y` must be nonzero mod 7 (otherwise `rankMod7 ≤ 12`).
  have hex_xy : ∃ x y : Fin 42, (schurEntry12 S P x y : ZMod 7) ≠ 0 := by
    by_contra hall
    push Not at hall
    let CP : Matrix (Fin 42) (Fin 12) (ZMod 7) := Matrix.of fun x i => Ms7 x (P i)
    have hMs_fac : Ms7 = CP * (MP7⁻¹ * CPᵀ) := by
      have hinv : MP7⁻¹ = MP7.det⁻¹ • MP7.adjugate := by
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
      ext x y
      have hxy0 : (schurEntry12 S P x y : ZMod 7) = 0 := hall x y
      have hcast : (schurEntry12 S P x y : ZMod 7) =
          MP7.det * Ms7 x y - (CP * MP7.adjugate * CPᵀ) x y := by
        have hdet_map : (MP.det : ZMod 7) = MP7.det := (det_map_hom f7 MP).symm
        have hadj_map : MP.adjugate.map f7 = MP7.adjugate := (adjugate_map_hom f7 MP).symm
        unfold schurEntry12
        change ((MP.det * MsSMat S x y -
          (fun i => MsSMat S (P i) x) ⬝ᵥ MP.adjugate.mulVec (fun j => MsSMat S (P j) y) : ℤ) : ZMod 7) = _
        rw [Int.cast_sub, Int.cast_mul, hdet_map]
        congr 1
        simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul, CP, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hij := congrFun (congrFun hadj_map i) j
        simp only [Matrix.map_apply, f7, Int.coe_castRingHom] at hij
        have hsymx : Ms7 x (P i) = (MsSMat S (P i) x : ZMod 7) := by
          simp [Ms7, f7, hMs_sym x (P i)]
        have hsymy : Ms7 y (P j) = (MsSMat S (P j) y : ZMod 7) := by
          simp [Ms7, f7, hMs_sym y (P j)]
        rw [hij, hsymx, hsymy]; ring
      rw [hcast] at hxy0
      have hmul_eq : MP7.det * Ms7 x y = (CP * MP7.adjugate * CPᵀ) x y := sub_eq_zero.mp hxy0
      apply mul_left_cancel₀ hMP7_det
      rw [hmul_eq, hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hMP7_det, one_mul, Matrix.mul_assoc]
    have hle12 : rankMod7 (MsSMat S) ≤ 12 := by
      unfold rankMod7
      change Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin Ms7)) ≤ 12
      rw [hMs_fac]
      have h1 := finrank_range_mul_le_left CP (MP7⁻¹ * CPᵀ)
      have h2 : Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin CP)) ≤ 12 := by
        have h3 := LinearMap.finrank_range_le (Matrix.mulVecLin CP)
        rwa [Module.finrank_fin_fun] at h3
      exact h1.trans h2
    omega
  obtain ⟨x, y, hxy_ne⟩ := hex_xy
  by_cases hxx : (schurEntry12 S P x x : ZMod 7) ≠ 0
  · refine ⟨x, ?_⟩
    rw [det_map_intCast, det_extendPivot12 h P hMP_det_ne x]; exact hxx
  · push Not at hxx
    by_cases hyy : (schurEntry12 S P y y : ZMod 7) ≠ 0
    · refine ⟨y, ?_⟩
      rw [det_map_intCast, det_extendPivot12 h P hMP_det_ne y]; exact hyy
    · -- Both diagonal entries vanish mod 7 while `schurEntry12 S P x y ≠ 0 (mod 7)`:
      -- the `14 × 14` principal submatrix on `P ∪ {x, y}` has nonzero det mod 7, contradicting M8!
      push Not at hyy
      exfalso
      let pair : Fin 2 → Fin 42 := ![x, y]
      let idx14 : Fin 14 → Fin 42 := fun i => (Sum.elim P pair) (finSumFinEquiv.symm i)
      let M14 : Matrix (Fin 12 ⊕ Fin 2) (Fin 12 ⊕ Fin 2) ℤ :=
        ((MsSMat S).submatrix idx14 idx14).submatrix finSumFinEquiv finSumFinEquiv
      let C12 : Matrix (Fin 12) (Fin 2) ℤ := Matrix.of fun i j => MsSMat S (P i) (pair j)
      let C21 : Matrix (Fin 2) (Fin 12) ℤ := Matrix.of fun i j => MsSMat S (pair i) (P j)
      let C22 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => MsSMat S (pair i) (pair j)
      have hM14_blk : M14 = Matrix.fromBlocks MP C12 C21 C22 := by
        ext a b; cases a <;> cases b <;> simp [M14, idx14, MP, C12, C21, C22]
      have hschur := det_fromBlocks_fin2_int MP C12 C21 C22 hMP_det_ne
      rw [← hM14_blk] at hschur
      have hM14_det0 : (M14.det : ZMod 7) = 0 := by
        have h1 : M14.det = ((MsSMat S).submatrix idx14 idx14).det := by
          dsimp only [M14]
          exact Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := 12) (n := 2))
            ((MsSMat S).submatrix idx14 idx14)
        rw [h1, ← det_map_intCast]
        exact r13_minor14_det_zero h idx14
      have hS2_entry : ∀ i j : Fin 2,
          (MP.det • C22 - C21 * MP.adjugate * C12) i j = schurEntry12 S P (pair i) (pair j) := by
        intro i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, C22, C21, C12,
          Matrix.mul_apply, Matrix.of_apply, schurEntry12, dotProduct, Matrix.mulVec,
          Finset.sum_mul, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [hMs_sym (pair i) (P r)]; ring
      have hS2_det : (MP.det • C22 - C21 * MP.adjugate * C12).det =
          schurEntry12 S P x x * schurEntry12 S P y y - schurEntry12 S P x y * schurEntry12 S P x y := by
        rw [Matrix.det_fin_two, hS2_entry 0 0, hS2_entry 1 1, hS2_entry 0 1, hS2_entry 1 0]
        simp only [pair, Matrix.cons_val_zero, Matrix.cons_val_one, schurEntry12_symm h P y x]
      rw [hS2_det] at hschur
      have hmod := congrArg (Int.cast : ℤ → ZMod 7) hschur
      simp only [Int.cast_mul, Int.cast_sub, hM14_det0, mul_zero, hxx, hyy, zero_sub] at hmod
      exact mul_ne_zero hxy_ne hxy_ne (neg_eq_zero.mp hmod.symm)

/-- **Exact Integer Sylvester / Two-Stage Schur Identity (`r = 12` to `r = 13`):**
For any `P : Fin 12 → Fin 42` (`M_P.det ≠ 0`) and `p₁₃ : Fin 42` (`M_{P ∪ {p₁₃}}.det ≠ 0`),
`M_P.det * schurEntry S (extendPivot12 P p₁₃) x y =`
`  M_{P ∪ {p₁₃}}.det * schurEntry12 S P x y - schurEntry12 S P x p₁₃ * schurEntry12 S P p₁₃ y`. -/
theorem r12_schur_sylvester_identity {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 12 → Fin 42)
    (hP12 : ((MsSMat S).submatrix P P).det ≠ 0) (p₁₃ : Fin 42)
    (hP13 : ((MsSMat S).submatrix (extendPivot12 P p₁₃) (extendPivot12 P p₁₃)).det ≠ 0)
    (x y : Fin 42) :
    ((MsSMat S).submatrix P P).det * schurEntry S (extendPivot12 P p₁₃) x y =
      ((MsSMat S).submatrix (extendPivot12 P p₁₃) (extendPivot12 P p₁₃)).det *
          schurEntry12 S P x y -
        schurEntry12 S P x p₁₃ * schurEntry12 S P p₁₃ y := by
  have hMs_sym : ∀ a b, MsSMat S a b = MsSMat S b a := fun a b => by
    have := congrFun (congrFun (MsSMat_isSymm h).eq b) a
    simpa [Matrix.transpose_apply] using this
  let MP12 : Matrix (Fin 12) (Fin 12) ℤ := (MsSMat S).submatrix P P
  let P13 : Fin 13 → Fin 42 := extendPivot12 P p₁₃
  let MP13 : Matrix (Fin 13) (Fin 13) ℤ := (MsSMat S).submatrix P13 P13
  -- Consider the `14 × 14` bordered matrix `M14` on rows `P ∪ {p₁₃, x}`, cols `P ∪ {p₁₃, y}`.
  let rPair : Fin 2 → Fin 42 := ![p₁₃, x]
  let cPair : Fin 2 → Fin 42 := ![p₁₃, y]
  let r14 : Fin 12 ⊕ Fin 2 → Fin 42 := Sum.elim P rPair
  let c14 : Fin 12 ⊕ Fin 2 → Fin 42 := Sum.elim P cPair
  let M14 : Matrix (Fin 12 ⊕ Fin 2) (Fin 12 ⊕ Fin 2) ℤ := (MsSMat S).submatrix r14 c14
  -- 1. Compute `MP12.det * M14.det` via `12 + 2` block Schur complement (`det_fromBlocks_fin2_int`).
  let B12 : Matrix (Fin 12) (Fin 2) ℤ := Matrix.of fun i j => MsSMat S (P i) (cPair j)
  let C12 : Matrix (Fin 2) (Fin 12) ℤ := Matrix.of fun i j => MsSMat S (rPair i) (P j)
  let D12 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => MsSMat S (rPair i) (cPair j)
  have hM14_blk12 : M14 = Matrix.fromBlocks MP12 B12 C12 D12 := by
    ext a b; cases a <;> cases b <;> simp [M14, r14, c14, MP12, B12, C12, D12]
  have hS2_entry : ∀ i j : Fin 2,
      (MP12.det • D12 - C12 * MP12.adjugate * B12) i j = schurEntry12 S P (rPair i) (cPair j) := by
    intro i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, D12, C12, B12,
      Matrix.mul_apply, Matrix.of_apply, schurEntry12, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hMs_sym (rPair i) (P r)]; ring
  have hLHS12 : MP12.det * M14.det =
      MP13.det * schurEntry12 S P x y - schurEntry12 S P x p₁₃ * schurEntry12 S P p₁₃ y := by
    have h1 := det_fromBlocks_fin2_int MP12 B12 C12 D12 hP12
    rw [← hM14_blk12, Matrix.det_fin_two, hS2_entry 0 0, hS2_entry 1 1, hS2_entry 0 1,
      hS2_entry 1 0] at h1
    simp only [rPair, cPair, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [h1, det_extendPivot12 h P hP12 p₁₃]
    ring
  -- 2. Compute `M14.det` via `13 + 1` block Schur complement (`det_fromBlocks_fin1_int`).
  let e14 : Fin 13 ⊕ Fin 1 ≃ Fin 12 ⊕ Fin 2 :=
    (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin 1))).trans
      ((Equiv.sumAssoc (Fin 12) (Fin 1) (Fin 1)).trans
        (Equiv.sumCongr (Equiv.refl (Fin 12)) finSumFinEquiv))
  let B13 : Matrix (Fin 13) (Fin 1) ℤ := Matrix.of fun i _ => MsSMat S (P13 i) y
  let C13 : Matrix (Fin 1) (Fin 13) ℤ := Matrix.of fun _ j => MsSMat S x (P13 j)
  let D13 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => MsSMat S x y
  have hr14_e : ∀ a : Fin 13 ⊕ Fin 1, r14 (e14 a) = Sum.elim P13 (fun _ : Fin 1 => x) a := by
    intro a
    cases a with
    | inl i =>
      change r14 (e14 (Sum.inl i)) = P13 i
      simp only [e14, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, P13, extendPivot12]
      cases hfi : (finSumFinEquiv (m := 12) (n := 1)).symm i with
      | inl j => simp [r14]
      | inr k =>
        fin_cases k
        have h0 : (finSumFinEquiv (m := 1) (n := 1)) (Sum.inl 0) = (0 : Fin 2) := by decide
        simp [r14, rPair, h0]
    | inr k =>
      fin_cases k
      have h1 : (finSumFinEquiv (m := 1) (n := 1)) (Sum.inr 0) = (1 : Fin 2) := by decide
      simp [e14, r14, rPair, h1]
  have hc14_e : ∀ b : Fin 13 ⊕ Fin 1, c14 (e14 b) = Sum.elim P13 (fun _ : Fin 1 => y) b := by
    intro b
    cases b with
    | inl i =>
      change c14 (e14 (Sum.inl i)) = P13 i
      simp only [e14, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, P13, extendPivot12]
      cases hfi : (finSumFinEquiv (m := 12) (n := 1)).symm i with
      | inl j => simp [c14]
      | inr k =>
        fin_cases k
        have h0 : (finSumFinEquiv (m := 1) (n := 1)) (Sum.inl 0) = (0 : Fin 2) := by decide
        simp [c14, cPair, h0]
    | inr k =>
      fin_cases k
      have h1 : (finSumFinEquiv (m := 1) (n := 1)) (Sum.inr 0) = (1 : Fin 2) := by decide
      simp [e14, c14, cPair, h1]
  have hM14_blk13 : M14.submatrix e14 e14 = Matrix.fromBlocks MP13 B13 C13 D13 := by
    ext a b
    simp only [Matrix.submatrix_apply, M14, hr14_e, hc14_e]
    cases a <;> cases b <;> simp [MP13, B13, C13, D13]
  have hM14_eq_schur13 : M14.det = schurEntry S P13 x y := by
    rw [← Matrix.det_submatrix_equiv_self e14 M14, hM14_blk13,
      det_fromBlocks_fin1_int MP13 B13 C13 D13 hP13]
    unfold schurEntry
    congr 1
    simp only [B13, C13, Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hMs_sym x (P13 i)]; ring
  rw [← hM14_eq_schur13]
  exact hLHS12

/-- **Note 80 §2.3 Case `r = 12`, Step 3 (`7 ∣ b_f`):**
If `7 ∣ schurEntry12 S P x x` (so `x` lies in the mod-7 span of the 12-pivot `P`), then for any
`p₁₃ : Fin 42`, `7 ∣ schurEntry12 S P x p₁₃` (otherwise the `14 × 14` principal minor on
`P ∪ {p₁₃, x}` would be nonzero mod 7, contradicting `r13_minor14_det_zero`). -/
theorem r12_border_dvd_seven {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 12 → Fin 42)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (p₁₃ x : Fin 42) (hxx : (7 : ℤ) ∣ schurEntry12 S P x x) :
    (7 : ℤ) ∣ schurEntry12 S P x p₁₃ := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
  have hMs_sym : ∀ a b, MsSMat S a b = MsSMat S b a := fun a b => by
    have := congrFun (congrFun (MsSMat_isSymm h).eq b) a
    simpa [Matrix.transpose_apply] using this
  let MP : Matrix (Fin 12) (Fin 12) ℤ := (MsSMat S).submatrix P P
  have hMP_det_ne : MP.det ≠ 0 := fun h0 => by
    have h1 := det_map_intCast MP; rw [h0, Int.cast_zero] at h1; exact hP_det h1
  let pair : Fin 2 → Fin 42 := ![p₁₃, x]
  let idx14 : Fin 14 → Fin 42 := fun i => (Sum.elim P pair) (finSumFinEquiv.symm i)
  let M14 : Matrix (Fin 12 ⊕ Fin 2) (Fin 12 ⊕ Fin 2) ℤ :=
    ((MsSMat S).submatrix idx14 idx14).submatrix finSumFinEquiv finSumFinEquiv
  let C12 : Matrix (Fin 12) (Fin 2) ℤ := Matrix.of fun i j => MsSMat S (P i) (pair j)
  let C21 : Matrix (Fin 2) (Fin 12) ℤ := Matrix.of fun i j => MsSMat S (pair i) (P j)
  let C22 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => MsSMat S (pair i) (pair j)
  have hM14_blk : M14 = Matrix.fromBlocks MP C12 C21 C22 := by
    ext a b; cases a <;> cases b <;> simp [M14, idx14, MP, C12, C21, C22]
  have hschur := det_fromBlocks_fin2_int MP C12 C21 C22 hMP_det_ne
  rw [← hM14_blk] at hschur
  have hM14_det0 : (M14.det : ZMod 7) = 0 := by
    have h1 : M14.det = ((MsSMat S).submatrix idx14 idx14).det := by
      dsimp only [M14]
      exact Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := 12) (n := 2))
        ((MsSMat S).submatrix idx14 idx14)
    rw [h1, ← det_map_intCast]
    exact r13_minor14_det_zero h idx14
  have hS2_entry : ∀ i j : Fin 2,
      (MP.det • C22 - C21 * MP.adjugate * C12) i j = schurEntry12 S P (pair i) (pair j) := by
    intro i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, C22, C21, C12,
      Matrix.mul_apply, Matrix.of_apply, schurEntry12, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hMs_sym (pair i) (P r)]; ring
  have hS2_det : (MP.det • C22 - C21 * MP.adjugate * C12).det =
      schurEntry12 S P p₁₃ p₁₃ * schurEntry12 S P x x -
        schurEntry12 S P x p₁₃ * schurEntry12 S P x p₁₃ := by
    rw [Matrix.det_fin_two, hS2_entry 0 0, hS2_entry 1 1, hS2_entry 0 1, hS2_entry 1 0]
    simp only [pair, Matrix.cons_val_zero, Matrix.cons_val_one, schurEntry12_symm h P p₁₃ x]
  rw [hS2_det] at hschur
  have hxx0 : (schurEntry12 S P x x : ZMod 7) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hxx
  have hmod := congrArg (Int.cast : ℤ → ZMod 7) hschur
  simp only [Int.cast_mul, Int.cast_sub, hM14_det0, mul_zero, hxx0, zero_sub] at hmod
  exact mul_self_eq_zero.mp (neg_eq_zero.mp hmod.symm)

/-- **M9 Subcase (3) Headline Theorem 1 (`O(49)` invariance at `r = 12`, Note 80 §2.3 Case `r = 12`):**
For any `12 × 12` mod-7-nonsingular pivot `P`, any mod-7-nonsingular 13th pivot extension
`P13 = extendPivot12 P p₁₃`, and any `x, y : Fin 42` with `7 ∣ schurEntry12 S P x x` and
`7 ∣ schurEntry12 S P y y`:
1. `(49 : ℤ) ∣ (M_{P13}.det * schurEntry12 S P x y - M_P.det * schurEntry S P13 x y)` (via
   `Z2D1Reduction.mod49_invariance_step`);
2. `(7 : ℤ) ∣ schurEntry12 S P x y`;
3. `(J49_12 S P x y : ZMod 7) = (M_P.det : ZMod 7) * (M_{P13}.det : ZMod 7)⁻¹ * (J49 S P13 x y : ZMod 7)`. -/
theorem r12_schur_mod49_invariance {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 12 → Fin 42)
    (hP12_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (p₁₃ : Fin 42)
    (hP13_det : (((MsSMat S).submatrix (extendPivot12 P p₁₃) (extendPivot12 P p₁₃)).map
      (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (x y : Fin 42)
    (hxx : (7 : ℤ) ∣ schurEntry12 S P x x) (hyy : (7 : ℤ) ∣ schurEntry12 S P y y) :
    let MP12 := (MsSMat S).submatrix P P
    let P13 := extendPivot12 P p₁₃
    let MP13 := (MsSMat S).submatrix P13 P13
    (49 : ℤ) ∣ (MP13.det * schurEntry12 S P x y - MP12.det * schurEntry S P13 x y) ∧
    (7 : ℤ) ∣ schurEntry12 S P x y ∧
    (J49_12 S P x y : ZMod 7) =
      (MP12.det : ZMod 7) * (MP13.det : ZMod 7)⁻¹ * (J49 S P13 x y : ZMod 7) := by
  intro MP12 P13 MP13
  have hMP12_mod7 : (MP12.det : ZMod 7) ≠ 0 := by
    rw [← det_map_intCast MP12]; exact hP12_det
  have hMP13_mod7 : (MP13.det : ZMod 7) ≠ 0 := by
    rw [← det_map_intCast MP13]; exact hP13_det
  have hMP12_ne : MP12.det ≠ 0 := fun h0 => hMP12_mod7 (by rw [h0, Int.cast_zero])
  have hMP13_ne : MP13.det ≠ 0 := fun h0 => hMP13_mod7 (by rw [h0, Int.cast_zero])
  have hsyl := r12_schur_sylvester_identity h P hMP12_ne p₁₃ hMP13_ne x y
  have hbx : (7 : ℤ) ∣ schurEntry12 S P x p₁₃ := r12_border_dvd_seven h P hP12_det p₁₃ x hxx
  have hby : (7 : ℤ) ∣ schurEntry12 S P p₁₃ y := by
    rw [schurEntry12_symm h P p₁₃ y]
    exact r12_border_dvd_seven h P hP12_det p₁₃ y hyy
  have h49_prod : (49 : ℤ) ∣ schurEntry12 S P x p₁₃ * schurEntry12 S P p₁₃ y := by
    simpa [mul_one] using Matrix99.Z2D1Reduction.mod49_invariance_step
      (schurEntry12 S P x p₁₃) (schurEntry12 S P p₁₃ y) 1 hbx hby
  have hdiff_eq : MP13.det * schurEntry12 S P x y - MP12.det * schurEntry S P13 x y =
      schurEntry12 S P x p₁₃ * schurEntry12 S P p₁₃ y := by linarith
  have h49 : (49 : ℤ) ∣ (MP13.det * schurEntry12 S P x y - MP12.det * schurEntry S P13 x y) := by
    rw [hdiff_eq]; exact h49_prod
  have h7_13 : (7 : ℤ) ∣ schurEntry S P13 x y := schurEntry_dvd_seven h P13 hP13_det x y
  have h7_12 : (7 : ℤ) ∣ schurEntry12 S P x y := by
    have h7_diff : (7 : ℤ) ∣ (MP13.det * schurEntry12 S P x y - MP12.det * schurEntry S P13 x y) :=
      dvd_trans ⟨7, by norm_num⟩ h49
    have h7_prod : (7 : ℤ) ∣ MP13.det * schurEntry12 S P x y := by
      have h1 := dvd_add h7_diff (dvd_mul_of_dvd_right h7_13 MP12.det)
      simpa [sub_add_cancel] using h1
    exact dvd_pow_seven_of_mul_coprime (m := 1) hMP13_mod7 (by simpa using h7_prod)
  have h7_J49 : (7 : ℤ) ∣ (MP13.det * J49_12 S P x y - MP12.det * J49 S P13 x y) := by
    obtain ⟨t, ht⟩ := h49
    refine ⟨t, ?_⟩
    have h12 : 7 * J49_12 S P x y = schurEntry12 S P x y := Int.mul_ediv_cancel' h7_12
    have h13 : 7 * J49 S P13 x y = schurEntry S P13 x y := Int.mul_ediv_cancel' h7_13
    apply mul_left_cancel₀ (by decide : (7 : ℤ) ≠ 0)
    calc
      7 * (MP13.det * J49_12 S P x y - MP12.det * J49 S P13 x y)
          = MP13.det * (7 * J49_12 S P x y) - MP12.det * (7 * J49 S P13 x y) := by ring
      _ = MP13.det * schurEntry12 S P x y - MP12.det * schurEntry S P13 x y := by rw [h12, h13]
      _ = 49 * t := ht
      _ = 7 * (7 * t) := by ring
  have hmod7 : ((MP13.det * J49_12 S P x y - MP12.det * J49 S P13 x y : ℤ) : ZMod 7) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h7_J49
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, sub_eq_zero] at hmod7
  have hJ49_eq : (J49_12 S P x y : ZMod 7) =
      (MP12.det : ZMod 7) * (MP13.det : ZMod 7)⁻¹ * (J49 S P13 x y : ZMod 7) := by
    apply mul_left_cancel₀ hMP13_mod7
    calc
      (MP13.det : ZMod 7) * (J49_12 S P x y : ZMod 7)
          = (MP12.det : ZMod 7) * (J49 S P13 x y : ZMod 7) := hmod7
      _ = ((MP13.det : ZMod 7) * (MP13.det : ZMod 7)⁻¹) *
            ((MP12.det : ZMod 7) * (J49 S P13 x y : ZMod 7)) := by
            rw [mul_inv_cancel₀ hMP13_mod7, one_mul]
      _ = (MP13.det : ZMod 7) *
            ((MP12.det : ZMod 7) * (MP13.det : ZMod 7)⁻¹ * (J49 S P13 x y : ZMod 7)) := by ring
  exact ⟨h49, h7_12, hJ49_eq⟩

/-- **M9 Subcase (3) Headline Theorem 2 (`Leg49` at `r = 12`, Note 80 §2.3 Case `r = 12`):**
For any `12 × 12` mod-7-nonsingular pivot `P` and any pair `o₁, o₂ : Fin 42` with
`7 ∣ schurEntry12 S P o₁ o₁` and `7 ∣ schurEntry12 S P o₂ o₂`, the `2 × 2` determinant of
`J49_12 S P` on `{o₁, o₂}` lies in `{0, 1, 2, 4} (mod 7)`. -/
theorem r12_leg49_schur_det_qr7 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 12 → Fin 42)
    (hP12_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (o₁ o₂ : Fin 42)
    (ho₁ : (7 : ℤ) ∣ schurEntry12 S P o₁ o₁) (ho₂ : (7 : ℤ) ∣ schurEntry12 S P o₂ o₂) :
    let a := J49_12 S P o₁ o₁
    let b := J49_12 S P o₁ o₂
    let c := J49_12 S P o₂ o₂
    (a * c - b * b) % 7 = 0 ∨ (a * c - b * b) % 7 = 1 ∨
    (a * c - b * b) % 7 = 2 ∨ (a * c - b * b) % 7 = 4 := by
  intro a b c
  have hr13 : rankMod7 (MsSMat S) = 13 := r12_forces_global_rank13 h P hP12_det
  obtain ⟨p₁₃, hP13_det⟩ := r12_exists_pivot13_extension h P hP12_det
  let P13 := extendPivot12 P p₁₃
  let MP12 := (MsSMat S).submatrix P P
  let MP13 := (MsSMat S).submatrix P13 P13
  let lam : ZMod 7 := (MP12.det : ZMod 7) * (MP13.det : ZMod 7)⁻¹
  have hlam_ne : lam ≠ 0 := by
    have h12 : (MP12.det : ZMod 7) ≠ 0 := by rw [← det_map_intCast MP12]; exact hP12_det
    have h13 : (MP13.det : ZMod 7) ≠ 0 := by rw [← det_map_intCast MP13]; exact hP13_det
    exact mul_ne_zero h12 (inv_ne_zero h13)
  have ha := (r12_schur_mod49_invariance h P hP12_det p₁₃ hP13_det o₁ o₁ ho₁ ho₁).2.2
  have hb := (r12_schur_mod49_invariance h P hP12_det p₁₃ hP13_det o₁ o₂ ho₁ ho₂).2.2
  have hc := (r12_schur_mod49_invariance h P hP12_det p₁₃ hP13_det o₂ o₂ ho₂ ho₂).2.2
  have hdet_eq : ((a * c - b * b : ℤ) : ZMod 7) =
      (lam * lam) * ((J49 S P13 o₁ o₁ * J49 S P13 o₂ o₂ -
        J49 S P13 o₁ o₂ * J49 S P13 o₁ o₂ : ℤ) : ZMod 7) := by
    simp only [Int.cast_sub, Int.cast_mul, a, b, c, ha, hb, hc, lam]
    ring
  have h13_qr := leg49_schur_det_qr7 h hr13 P13 hP13_det o₁ o₂
  have hchi13 : chi7 ((J49 S P13 o₁ o₁ * J49 S P13 o₂ o₂ -
      J49 S P13 o₁ o₂ * J49 S P13 o₁ o₂ : ℤ) : ZMod 7) = 0 ∨
      chi7 ((J49 S P13 o₁ o₁ * J49 S P13 o₂ o₂ -
      J49 S P13 o₁ o₂ * J49 S P13 o₁ o₂ : ℤ) : ZMod 7) = 1 := by
    have heq : ∀ z : ℤ, ∀ r : ℕ, z % 7 = (r : ℤ) → (z : ZMod 7) = (r : ZMod 7) := by
      intro z r hr
      have hdvd : (7 : ℤ) ∣ z - (r : ℤ) := by
        refine ⟨z / 7, ?_⟩
        have := Int.mul_ediv_add_emod z 7
        omega
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hdvd
      rw [Int.cast_sub, Int.cast_natCast, sub_eq_zero] at h0
      exact h0
    rcases h13_qr with h0 | h1 | h2 | h4
    · left; rw [heq _ 0 h0]; decide
    · right; rw [heq _ 1 h1]; decide
    · right; rw [heq _ 2 h2]; decide
    · right; rw [heq _ 4 h4]; decide
  have hchi12 : chi7 ((a * c - b * b : ℤ) : ZMod 7) = 0 ∨
      chi7 ((a * c - b * b : ℤ) : ZMod 7) = 1 := by
    rw [hdet_eq, chi7_mul, chi7_sq_of_ne_zero lam hlam_ne, one_mul]
    exact hchi13
  have hQR_zmod : ((a * c - b * b : ℤ) : ZMod 7) = 0 ∨ ((a * c - b * b : ℤ) : ZMod 7) = 1 ∨
      ((a * c - b * b : ℤ) : ZMod 7) = 2 ∨ ((a * c - b * b : ℤ) : ZMod 7) = 4 := by
    have haux : ∀ t : ZMod 7, (chi7 t = 0 ∨ chi7 t = 1) → t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 4 := by decide
    exact haux _ hchi12
  have heq_mod : ∀ r : ℕ, r < 7 → ((a * c - b * b : ℤ) : ZMod 7) = (r : ZMod 7) →
      (a * c - b * b) % 7 = (r : ℤ) := by
    intro r hr heq
    have hdvd : (7 : ℤ) ∣ (a * c - b * b) - (r : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      rw [Int.cast_sub, heq, Int.cast_natCast, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    have hrew : a * c - b * b = (r : ℤ) + 7 * t := by linarith
    rw [hrew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rcases hQR_zmod with h0 | h1 | h2 | h4
  · left; exact heq_mod 0 (by decide) (by simpa using h0)
  · right; left; exact heq_mod 1 (by decide) (by simpa using h1)
  · right; right; left; exact heq_mod 2 (by decide) (by simpa using h2)
  · right; right; right; exact heq_mod 4 (by decide) (by simpa using h4)

/-- **M9 Subcase (3) Headline Theorem 3 (`Rank2_49` at `r = 12` over `ZMod 7`, Note 80 §2.3 Case `r = 12`):**
Every `3 × 3` minor of `J49_12 S P` on indices whose diagonal `schurEntry12` vanishes mod 7
vanishes over `ZMod 7`. -/
theorem r12_rank2_49_minor3_zero_mod7 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 12 → Fin 42)
    (hP12_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (rIdx cIdx : Fin 3 → Fin 42)
    (hr : ∀ i : Fin 3, (7 : ℤ) ∣ schurEntry12 S P (rIdx i) (rIdx i))
    (hc : ∀ j : Fin 3, (7 : ℤ) ∣ schurEntry12 S P (cIdx j) (cIdx j)) :
    ((Matrix.of fun i j : Fin 3 => J49_12 S P (rIdx i) (cIdx j)).map
      (Int.cast : ℤ → ZMod 7)).det = 0 := by
  obtain ⟨p₁₃, hP13_det⟩ := r12_exists_pivot13_extension h P hP12_det
  let P13 := extendPivot12 P p₁₃
  let MP12 := (MsSMat S).submatrix P P
  let MP13 := (MsSMat S).submatrix P13 P13
  let lam : ZMod 7 := (MP12.det : ZMod 7) * (MP13.det : ZMod 7)⁻¹
  have hmat : (Matrix.of fun i j : Fin 3 => J49_12 S P (rIdx i) (cIdx j)).map
      (Int.cast : ℤ → ZMod 7) =
      lam • (Matrix.of fun i j : Fin 3 => J49 S P13 (rIdx i) (cIdx j)).map
        (Int.cast : ℤ → ZMod 7) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (r12_schur_mod49_invariance h P hP12_det p₁₃ hP13_det (rIdx i) (cIdx j) (hr i) (hc j)).2.2
  rw [hmat, Matrix.det_smul, Fintype.card_fin,
    r13_rank2_49_minor3_zero_mod7 h P13 hP13_det rIdx cIdx, mul_zero]

/-- **M9 Subcase (3) (`Rank2_49` at `r = 12`, `% 7 = 0` principal-minor form):** -/
theorem r12_rank2_49_minor3_emod7 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 12 → Fin 42)
    (hP12_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (o₁ o₂ o₃ : Fin 42)
    (h1 : (7 : ℤ) ∣ schurEntry12 S P o₁ o₁)
    (h2 : (7 : ℤ) ∣ schurEntry12 S P o₂ o₂)
    (h3 : (7 : ℤ) ∣ schurEntry12 S P o₃ o₃) :
    (Matrix.of fun i j : Fin 3 => J49_12 S P (![o₁, o₂, o₃] i) (![o₁, o₂, o₃] j)).det % 7 = 0 := by
  have hall : ∀ i : Fin 3, (7 : ℤ) ∣ schurEntry12 S P (![o₁, o₂, o₃] i) (![o₁, o₂, o₃] i) := by
    intro i; fin_cases i <;> simpa using ‹_›
  have hz : ((Matrix.of fun i j : Fin 3 => J49_12 S P (![o₁, o₂, o₃] i) (![o₁, o₂, o₃] j)).det : ZMod 7) = 0 := by
    rw [← det_map_intCast]
    exact r12_rank2_49_minor3_zero_mod7 h P hP12_det ![o₁, o₂, o₃] ![o₁, o₂, o₃] hall hall
  exact Int.dvd_iff_emod_eq_zero.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hz)

/-- **Bridge from a rank-12 principal submatrix `B = M_sS|_I` (Note 80 §2.3):**
If `B = (MsSMat S).submatrix idx idx` has `rankMod7 B = 12`, and `P : Fin 12 → Fin 42` is a
mod-7-nonsingular pivot contained in `idx` (`∀ i, ∃ k, idx k = P i`), then EVERY entry
`schurEntry12 S P (idx k) (idx l)` is divisible by `7`. -/
theorem r12_submatrix_schurEntry12_dvd_seven {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) {m : ℕ} (idx : Fin m → Fin 42)
    (hB_rank : rankMod7 ((MsSMat S).submatrix idx idx) = 12)
    (P : Fin 12 → Fin 42)
    (hP_in : ∀ i : Fin 12, ∃ k : Fin m, idx k = P i)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (k l : Fin m) :
    (7 : ℤ) ∣ schurEntry12 S P (idx k) (idx l) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
  choose fP hfP using hP_in
  let f7 : ℤ →+* ZMod 7 := Int.castRingHom (ZMod 7)
  let B7 : Matrix (Fin m) (Fin m) (ZMod 7) := ((MsSMat S).submatrix idx idx).map f7
  let MP : Matrix (Fin 12) (Fin 12) ℤ := (MsSMat S).submatrix P P
  let MP7 : Matrix (Fin 12) (Fin 12) (ZMod 7) := MP.map f7
  let Ms7 : Matrix (Fin 42) (Fin 42) (ZMod 7) := (MsSMat S).map f7
  let rIdx : Fin 12 ⊕ Fin 1 → Fin m := Sum.elim fP (fun _ => k)
  let cIdx : Fin 12 ⊕ Fin 1 → Fin m := Sum.elim fP (fun _ => l)
  let M13 : Matrix (Fin 12 ⊕ Fin 1) (Fin 12 ⊕ Fin 1) (ZMod 7) := B7.submatrix rIdx cIdx
  have hM13_det : M13.det = 0 := by
    by_contra hne
    have hunit : IsUnit M13.det := isUnit_iff_ne_zero.mpr hne
    have hsurj : LinearMap.range (Matrix.mulVecLin M13) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      refine ⟨M13⁻¹.mulVec v, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M13 hunit,
        Matrix.one_mulVec]
    have hr13 : Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin M13)) = 13 := by
      rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card]; simp
    let PR : Matrix (Fin 12 ⊕ Fin 1) (Fin m) (ZMod 7) :=
      Matrix.of fun i a => if a = rIdx i then 1 else 0
    let PC : Matrix (Fin m) (Fin 12 ⊕ Fin 1) (ZMod 7) :=
      Matrix.of fun a j => if a = cIdx j then 1 else 0
    have hM13_eq : M13 = PR * B7 * PC := by
      ext i j
      simp only [M13, Matrix.submatrix_apply, Matrix.mul_apply, PR, PC, Matrix.of_apply]
      rw [Finset.sum_eq_single (cIdx j)]
      · simp [Finset.sum_ite_eq']
      · intro a _ ha; simp [ha]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hle : Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin M13)) ≤
        rankMod7 ((MsSMat S).submatrix idx idx) := by
      rw [hM13_eq]
      exact (finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)
    omega
  have hM13_blocks : M13 = Matrix.fromBlocks MP7
      (Matrix.of fun i (_ : Fin 1) => Ms7 (P i) (idx l))
      (Matrix.of fun (_ : Fin 1) j => Ms7 (idx k) (P j))
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => Ms7 (idx k) (idx l)) := by
    ext a b; cases a <;> cases b <;> simp [M13, B7, MP7, MP, rIdx, cIdx, Ms7, f7, hfP]
  have hMP7_det_ne : MP7.det ≠ 0 := by
    have heq : MP7 = ((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7) := by ext i j; rfl
    rwa [heq]
  have hschur0 := det_fromBlocks_fin1_field MP7
    (Matrix.of fun i (_ : Fin 1) => Ms7 (P i) (idx l))
    (Matrix.of fun (_ : Fin 1) j => Ms7 (idx k) (P j))
    (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => Ms7 (idx k) (idx l))
    hMP7_det_ne (by rw [← hM13_blocks]; exact hM13_det)
  have hMs_sym : ∀ a b, Ms7 a b = Ms7 b a := fun a b => by
    have h1 := congrFun (congrFun (MsSMat_isSymm h).eq b) a
    simpa [Ms7, f7, Matrix.transpose_apply] using congrArg f7 h1
  have hval_zero : MP7.det * Ms7 (idx k) (idx l) -
      (fun i => Ms7 (P i) (idx k)) ⬝ᵥ MP7.adjugate.mulVec (fun j => Ms7 (P j) (idx l)) = 0 := by
    have hterm : ((Matrix.of fun (_ : Fin 1) j => Ms7 (idx k) (P j)) * MP7.adjugate *
        (Matrix.of fun i (_ : Fin 1) => Ms7 (P i) (idx l))) 0 0 =
        (fun i => Ms7 (P i) (idx k)) ⬝ᵥ MP7.adjugate.mulVec (fun j => Ms7 (P j) (idx l)) := by
      simp only [Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      rw [hMs_sym (idx k) (P j)]; ring
    rw [hterm] at hschur0
    exact hschur0
  have hcast : ((schurEntry12 S P (idx k) (idx l) : ℤ) : ZMod 7) =
      MP7.det * Ms7 (idx k) (idx l) -
        (fun i => Ms7 (P i) (idx k)) ⬝ᵥ MP7.adjugate.mulVec (fun j => Ms7 (P j) (idx l)) := by
    have hdet_map : (MP.det : ZMod 7) = MP7.det := (det_map_hom f7 MP).symm
    have hadj_map : MP.adjugate.map f7 = MP7.adjugate := (adjugate_map_hom f7 MP).symm
    have h1 : ((MP.det * MsSMat S (idx k) (idx l) : ℤ) : ZMod 7) = MP7.det * Ms7 (idx k) (idx l) := by
      rw [Int.cast_mul, hdet_map]; rfl
    have h2 : (((fun i => MsSMat S (P i) (idx k)) ⬝ᵥ
        MP.adjugate.mulVec (fun j => MsSMat S (P j) (idx l)) : ℤ) : ZMod 7) =
        (fun i => Ms7 (P i) (idx k)) ⬝ᵥ MP7.adjugate.mulVec (fun j => Ms7 (P j) (idx l)) := by
      simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => congrArg (Ms7 (P i) (idx k) * ·) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij := congrFun (congrFun hadj_map i) j
      simp only [Matrix.map_apply, f7, Int.coe_castRingHom] at hij
      rw [hij]; rfl
    unfold schurEntry12
    change ((MP.det * MsSMat S (idx k) (idx l) -
      (fun i => MsSMat S (P i) (idx k)) ⬝ᵥ MP.adjugate.mulVec (fun j => MsSMat S (P j) (idx l)) : ℤ) : ZMod 7) = _
    rw [Int.cast_sub, h1, h2]
  rw [hcast, hval_zero]

/-- **Note 80 §2.3 Case `r = 12` (`Leg49` directly on a rank-12 principal submatrix `B = M_sS|_I`):** -/
theorem r12_submatrix_leg49 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) {m : ℕ} (idx : Fin m → Fin 42)
    (hB_rank : rankMod7 ((MsSMat S).submatrix idx idx) = 12)
    (P : Fin 12 → Fin 42)
    (hP_in : ∀ i : Fin 12, ∃ k : Fin m, idx k = P i)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (k₁ k₂ : Fin m) :
    let a := J49_12 S P (idx k₁) (idx k₁)
    let b := J49_12 S P (idx k₁) (idx k₂)
    let c := J49_12 S P (idx k₂) (idx k₂)
    (a * c - b * b) % 7 = 0 ∨ (a * c - b * b) % 7 = 1 ∨
    (a * c - b * b) % 7 = 2 ∨ (a * c - b * b) % 7 = 4 :=
  r12_leg49_schur_det_qr7 h P hP_det (idx k₁) (idx k₂)
    (r12_submatrix_schurEntry12_dvd_seven h idx hB_rank P hP_in hP_det k₁ k₁)
    (r12_submatrix_schurEntry12_dvd_seven h idx hB_rank P hP_in hP_det k₂ k₂)

/-- **Note 80 §2.3 Case `r = 12` (`Rank2_49` directly on a rank-12 principal submatrix `B = M_sS|_I`):** -/
theorem r12_submatrix_rank2_49 {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) {m : ℕ} (idx : Fin m → Fin 42)
    (hB_rank : rankMod7 ((MsSMat S).submatrix idx idx) = 12)
    (P : Fin 12 → Fin 42)
    (hP_in : ∀ i : Fin 12, ∃ k : Fin m, idx k = P i)
    (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)
    (rK cK : Fin 3 → Fin m) :
    ((Matrix.of fun i j : Fin 3 => J49_12 S P (idx (rK i)) (idx (cK j))).map
      (Int.cast : ℤ → ZMod 7)).det = 0 :=
  r12_rank2_49_minor3_zero_mod7 h P hP_det (idx ∘ rK) (idx ∘ cK)
    (fun i => r12_submatrix_schurEntry12_dvd_seven h idx hB_rank P hP_in hP_det (rK i) (rK i))
    (fun j => r12_submatrix_schurEntry12_dvd_seven h idx hB_rank P hP_in hP_det (cK j) (cK j))

end Rank12Invariance

end R13Downstream
end ConwayLattice

#print axioms ConwayLattice.R13Downstream.exists_unimodular_block_qr7
#print axioms ConwayLattice.R13Downstream.r13_leg_pivot_qr7
#print axioms ConwayLattice.R13Downstream.schurEntry_dvd_seven
#print axioms ConwayLattice.R13Downstream.leg49_schur_det_qr7
#print axioms ConwayLattice.R13Downstream.r13_schur_val7_odd_mod343
#print axioms ConwayLattice.R13Downstream.r13_schur_anisotropic_mod7
#print axioms ConwayLattice.R13Downstream.r13_schur_leg49_minor_qr7
#print axioms ConwayLattice.R13Downstream.rankMod7_eq_13_of_pivot13
#print axioms ConwayLattice.R13Downstream.exists_anisotropic_gram2_factorization
#print axioms ConwayLattice.R13Downstream.r13_schur_val7_odd_pow
#print axioms ConwayLattice.R13Downstream.r13_schur_val7_odd_linear_mod343
#print axioms ConwayLattice.R13Downstream.r13_schur_val7_odd_diag_mod343
#print axioms ConwayLattice.R13Downstream.r13_schur_val7_odd_pair_mod343
#print axioms ConwayLattice.R13Downstream.r13_rank2_49_minor3_zero_int
#print axioms ConwayLattice.R13Downstream.r13_rank2_49_minor3_zero_mod7
#print axioms ConwayLattice.R13Downstream.r13_rank2_49_minor3_emod7
#print axioms ConwayLattice.R13Downstream.r13_rank2_49_finrank_le_two
#print axioms ConwayLattice.R13Downstream.det_extendPivot12
#print axioms ConwayLattice.R13Downstream.r12_forces_global_rank13
#print axioms ConwayLattice.R13Downstream.r12_exists_pivot13_extension
#print axioms ConwayLattice.R13Downstream.r12_schur_sylvester_identity
#print axioms ConwayLattice.R13Downstream.r12_border_dvd_seven
#print axioms ConwayLattice.R13Downstream.r12_schur_mod49_invariance
#print axioms ConwayLattice.R13Downstream.r12_leg49_schur_det_qr7
#print axioms ConwayLattice.R13Downstream.r12_rank2_49_minor3_zero_mod7
#print axioms ConwayLattice.R13Downstream.r12_rank2_49_minor3_emod7
#print axioms ConwayLattice.R13Downstream.r12_submatrix_schurEntry12_dvd_seven
#print axioms ConwayLattice.R13Downstream.r12_submatrix_leg49
#print axioms ConwayLattice.R13Downstream.r12_submatrix_rank2_49
