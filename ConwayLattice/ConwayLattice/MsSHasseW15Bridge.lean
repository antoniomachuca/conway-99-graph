/-
  Wave 5, Track 1, Deliverable 1B — Part 2 (QuotientSystem / Rank22System bridge).

  Promoted from Wave 5 Track 1 Deliverable 1B (split); imports the precompiled `MsSHasse2Adic` and
  `MsSExactSquare` modules so only the 7 bridge theorems elaborate on top of the
  `ConwayLattice` environment.

  NOT formalized here (PENDING in Lean): identification of `hil2` with the 2-adic Hilbert
  symbol, Hasse-Witt invariance under rational congruence, 7-adic/other places, and the
  Hasse-Minkowski theorem.  `r00` and `hZ2` remain PENDING.
-/
import ConwayLattice.MsSHasse2Adic
import ConwayLattice.MsSExactSquare

namespace ConwayLattice
namespace MsSHasseW15

open Matrix ConwayLattice ConwayLattice.Corank0SqBridge ConwayLattice.MsSExactSquare
open Matrix99.Z2Quotient (QuotientSystem)
open ConwayLattice.R13Bridge (MsSMat rankMod7 Rank22System mkRank22System V4Mat
  V4Mat_mul_Mp_mul_transpose Ix)
open ConwayLattice.Order2Frame (Mp_sys)

/-! ## Part 4. The rank-22 lattice of a `QuotientSystem` -/

/-- A diagonalisation of `N = sys.A` carrying the 2-adic data of class `W15`. -/
theorem rank22_diag_two_adic {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (sys : Rank22System S) :
    ∃ (T : Matrix (Fin 22) (Fin 22) ℤ) (d : Fin 22 → ℤ),
      Odd T.det ∧ Tᵀ * sys.A * T = diagonal d ∧ (∀ i, Odd (d i)) ∧
      ((∑ i, d i : ℤ) : ZMod 8) = 2 ∧ ((∏ i, d i : ℤ) : ZMod 8) = 1 ∧ hasse2 d = -1 := by
  have hdet : Odd sys.A.det := by
    rw [sys.hA_det]
    exact Odd.pow (by decide)
  have hodd : ∃ i, Odd (sys.A i i) := by
    obtain ⟨i, hi⟩ := sys.hA_odd
    exact ⟨i, Int.not_even_iff_odd.mp hi⟩
  obtain ⟨T, d, hT, hTAT, hd⟩ :=
    odd_unimodular_diagonalizes 22 sys.A sys.hA_symm hdet (Or.inr hodd)
  have hsum : ((∑ i, d i : ℤ) : ZMod 8) = 2 := by
    rw [sum_diag_of_char sys.A T d sys.w hT hTAT hd sys.hw_char]
    rw [← ZMod.intCast_mod]
    change (((sys.w ⬝ᵥ sys.A.mulVec sys.w) % 8 : ℤ) : ZMod 8) = 2
    rw [sys.hw_norm_mod8]
    rfl
  have hprod : ((∏ i, d i : ℤ) : ZMod 8) = 1 := by
    have h1 := congrArg Matrix.det hTAT
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      sys.hA_det] at h1
    obtain ⟨t, ht⟩ := even_fifteen_sub_rank h
    have hk : sys.k = t + t := by rw [sys.hk_eq, ht]
    rw [← h1, hk]
    have h7 : ((7 : ℤ) : ZMod 8) ^ 2 = 1 := odd_sq_zmod8 (by decide)
    have e : T.det * 7 ^ (t + t) * T.det = T.det ^ 2 * (7 ^ 2) ^ t := by
      rw [pow_add, ← pow_mul, two_mul, pow_add]; ring
    rw [e, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_pow, odd_sq_zmod8 hT, h7,
      one_pow, one_mul]
  exact ⟨T, d, hT, hTAT, hd, hsum, hprod, hasse2_eq_neg_one d hd hsum hprod⟩

/-! ## Part 5. Rational congruence `N ≅ I_7 ⊥ M_sS|_{P,P}` and corank 0 / 1 -/

/-- Integral identity `T N Tᵀ = diag(64 I_7, 4 W)` where `M_sS = U W Uᵀ`. -/
theorem rank22_integral_congr {S : Fin 42 → Fin 42 → ℤ} (sys : Rank22System S)
    (U : Matrix (Fin 42) (Fin 15) ℤ) (V : Matrix (Fin 15) (Fin 42) ℤ)
    (W : Matrix (Fin 15) (Fin 15) ℤ) (hVU : V * U = 1) (hM : M_sS S = U * W * Uᵀ) :
    ∃ T : Matrix (Fin 7 ⊕ Fin 15) (Fin 22) ℤ,
      T * sys.A * Tᵀ = fromBlocks ((64 : ℤ) • 1) 0 0 ((4 : ℤ) • W) := by
  let Z : Matrix Ix (Fin 7 ⊕ Fin 15) ℤ := fromBlocks 1 0 0 U
  let Zl : Matrix (Fin 7 ⊕ Fin 15) Ix ℤ := fromBlocks 1 0 0 V
  let D : Matrix (Fin 7 ⊕ Fin 15) (Fin 7 ⊕ Fin 15) ℤ :=
    fromBlocks ((64 : ℤ) • 1) 0 0 ((4 : ℤ) • W)
  have hZ : Zl * Z = 1 := by
    simp only [Zl, Z, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hVU, fromBlocks_one]
  have hZt : Zᵀ * Zlᵀ = 1 := by rw [← transpose_mul, hZ, transpose_one]
  have hV4 : V4Mat * Mp_sys S * V4Matᵀ = Z * D * Zᵀ := by
    rw [V4Mat_mul_Mp_mul_transpose S, MsSMat_eq_M_sS, hM]
    simp only [Z, D, fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, smul_zero]
  refine ⟨Zl * V4Mat * sys.Rᵀ, ?_⟩
  calc (Zl * V4Mat * sys.Rᵀ) * sys.A * (Zl * V4Mat * sys.Rᵀ)ᵀ
      = Zl * (V4Mat * (sys.Rᵀ * sys.A * sys.R) * V4Matᵀ) * Zlᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = Zl * (Z * D * Zᵀ) * Zlᵀ := by rw [← sys.hM_eq, hV4]
    _ = (Zl * Z) * D * (Zᵀ * Zlᵀ) := by simp only [Matrix.mul_assoc]
    _ = D := by rw [hZ, hZt, Matrix.one_mul, Matrix.mul_one]

/-- **`N ≅_ℚ I_7 ⊥ M_sS|_{P,P}`** for every nonsingular 15-pivot `P`. -/
theorem rank22_congr_pivot {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (sys : Rank22System S) (P : Fin 15 → Fin 42)
    (hD : ((M_sS S).submatrix P P).det ≠ 0) :
    IsCongr (toQ sys.A) (plusI7 (toQ ((M_sS S).submatrix P P))) := by
  obtain ⟨U, V, W, hVU, hM, _, _, _⟩ := msS_saturated_factor h
  obtain ⟨T, hT⟩ := rank22_integral_congr sys U V W hVU hM
  obtain ⟨UP, hUP⟩ : ∃ UP : Matrix (Fin 15) (Fin 15) ℤ, UP = U.submatrix P id := ⟨_, rfl⟩
  have hMP : (M_sS S).submatrix P P = UP * W * UPᵀ := by
    rw [hUP]
    conv_lhs => rw [hM]
    exact submatrix_mul_three U W P P
  let K : Matrix (Fin 7 ⊕ Fin 15) (Fin 7 ⊕ Fin 15) ℚ :=
    fromBlocks ((8 : ℚ)⁻¹ • 1) 0 0 ((2 : ℚ)⁻¹ • toQ UP)
  have hTq : toQ T * toQ sys.A * (toQ T)ᵀ =
      fromBlocks ((64 : ℚ) • 1) 0 0 ((4 : ℚ) • toQ W) := by
    have := congrArg (fun X => toQ X) hT
    simp only [toQ, Matrix.map_mul, ← transpose_map, fromBlocks_map] at this ⊢
    rw [this]
    ext (i | i) (j | j) <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, map_zero, map_mul, apply_ite (Int.castRingHom ℚ), map_ofNat]
  have hMq : toQ ((M_sS S).submatrix P P) = toQ UP * toQ W * (toQ UP)ᵀ := by
    rw [hMP]
    simp only [toQ, Matrix.map_mul, ← transpose_map]
  have hcong : (K * toQ T) * toQ sys.A * (K * toQ T)ᵀ =
      plusI7 (toQ ((M_sS S).submatrix P P)) := by
    have e : (K * toQ T) * toQ sys.A * (K * toQ T)ᵀ =
        K * (toQ T * toQ sys.A * (toQ T)ᵀ) * Kᵀ := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [e, hTq, hMq]
    simp only [K, plusI7, fromBlocks_transpose, fromBlocks_multiply, transpose_zero,
      transpose_smul, transpose_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num
  have hne : (plusI7 (toQ ((M_sS S).submatrix P P))).det ≠ 0 := by
    rw [plusI7, det_fromBlocks_zero₁₂, det_one, one_mul]
    have hm : (toQ ((M_sS S).submatrix P P)).det =
        (Int.castRingHom ℚ) ((M_sS S).submatrix P P).det := (RingHom.map_det _ _).symm
    rw [hm]
    simpa using hD
  exact isCongr_of_det ((finSumFinEquiv (m := 7) (n := 15)).symm) _ _ _ hcong hne

/-- `N` itself carries the `W15` data. -/
theorem rank22_hasW15Data {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (sys : Rank22System S) : HasW15Data (toQ sys.A) := by
  obtain ⟨T, d, hT, hTAT, hd, hs, hp, hh⟩ := rank22_diag_two_adic h sys
  refine ⟨d, hd, ?_, hs, hp, hh⟩
  have hq : (toQ T)ᵀ * toQ sys.A * ((toQ T)ᵀ)ᵀ = diagonal fun i => (d i : ℚ) := by
    have := congrArg (fun X => toQ X) hTAT
    simp only [toQ, Matrix.map_mul, ← transpose_map, transpose_transpose] at this ⊢
    rw [this, diagonal_map (map_zero _)]
    rfl
  refine isCongr_of_det (Equiv.refl _) _ _ _ hq ?_
  rw [det_diagonal, Finset.prod_ne_zero_iff]
  intro i _
  have : d i ≠ 0 := by
    intro h0
    have := hd i
    rw [h0] at this
    exact (by decide : ¬ Odd (0 : ℤ)) this
  exact_mod_cast this

/-- **Corank 0.**  For every nonsingular 15-pivot, `I_7 ⊥ M_sS|_{P,P}` has the `W15` data. -/
theorem pivot15_hasW15Data {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 15 → Fin 42) (hD : ((M_sS S).submatrix P P).det ≠ 0) :
    HasW15Data (plusI7 (toQ ((M_sS S).submatrix P P))) := by
  let sys := mkRank22System h
  obtain ⟨d, hd, hc, rest⟩ := rank22_hasW15Data h sys
  exact ⟨d, hd, (rank22_congr_pivot h sys P hD).symm.trans hc, rest⟩

/-- Every nonsingular 14-pivot of `M_sS` extends to a nonsingular 15-pivot. -/
theorem exists_pivot15_extension {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 14 → Fin 42) (hD : ((M_sS S).submatrix P P).det ≠ 0) :
    ∃ x : Fin 42, ((M_sS S).submatrix (Sum.elim P (fun _ : Fin 1 => x))
      (Sum.elim P (fun _ : Fin 1 => x))).det ≠ 0 := by
  obtain ⟨U, V, W, hVU, hM, _, hW, _⟩ := msS_saturated_factor h
  obtain ⟨UP, hUP⟩ : ∃ UP : Matrix (Fin 14) (Fin 15) ℤ, UP = U.submatrix P id := ⟨_, rfl⟩
  have hMP : (M_sS S).submatrix P P = UP * (W * UPᵀ) := by
    rw [hUP, ← Matrix.mul_assoc]
    conv_lhs => rw [hM]
    ext i j
    simp [Matrix.mul_apply]
  let F : (Fin 15 → ℤ) → Matrix (Fin 15) (Fin 15) ℤ := fun r =>
    Matrix.of (Fin.lastCases r (fun i => UP i))
  have hFlast : ∀ r j, F r (Fin.last 14) j = r j := by
    intro r j; simp only [F, Matrix.of_apply, Fin.lastCases_last]
  have hFcast : ∀ r (i : Fin 14) j, F r i.castSucc j = UP i j := by
    intro r i j; simp only [F, Matrix.of_apply, Fin.lastCases_castSucc]
  obtain ⟨z, hz0, hz⟩ : ∃ z : Fin 15 → ℤ, z ≠ 0 ∧ F 0 *ᵥ z = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mpr
    exact det_eq_zero_of_row_eq_zero (Fin.last 14) fun j => by rw [hFlast]; rfl
  have hUPz : UP *ᵥ z = 0 := by
    funext i
    have := congrFun hz i.castSucc
    simp only [mulVec, dotProduct, hFcast, Pi.zero_apply] at this
    simpa [mulVec, dotProduct] using this
  have hzdet : (F z).det ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (show (F z * (F z)ᵀ).det = 0 by rw [det_mul, h0, zero_mul])
    have hFty : (F z)ᵀ *ᵥ y = 0 := by
      have : ((F z)ᵀ *ᵥ y) ⬝ᵥ ((F z)ᵀ *ᵥ y) = 0 := by
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hy, zero_dotProduct]
      exact dotProduct_self_eq_zero.mp this
    have hsplit : ∀ j, ∑ i : Fin 14, UP i j * y i.castSucc + z j * y (Fin.last 14) = 0 := by
      intro j
      have := congrFun hFty j
      simp only [mulVec, dotProduct, Fin.sum_univ_castSucc (n := 14), transpose_apply, hFcast,
        hFlast, Pi.zero_apply] at this
      exact this
    have hzz : z ⬝ᵥ z ≠ 0 := fun e => hz0 (dotProduct_self_eq_zero.mp e)
    have hlast : y (Fin.last 14) = 0 := by
      have h1 : ∑ j, z j * (∑ i : Fin 14, UP i j * y i.castSucc + z j * y (Fin.last 14)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hsplit j, mul_zero]
      have h2 : ∑ j, z j * (∑ i : Fin 14, UP i j * y i.castSucc) = 0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : ∑ j, UP i j * z j = 0 := congrFun hUPz i
        have : ∑ j, z j * (UP i j * y i.castSucc) = (∑ j, UP i j * z j) * y i.castSucc := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, hi, zero_mul]
      simp only [mul_add, Finset.sum_add_distrib] at h1
      rw [h2, zero_add] at h1
      have h3 : (z ⬝ᵥ z) * y (Fin.last 14) = 0 := by
        rw [dotProduct, Finset.sum_mul, ← h1]
        exact Finset.sum_congr rfl fun j _ => by ring
      exact (mul_eq_zero.mp h3).resolve_left hzz
    have hrest : (fun i : Fin 14 => y i.castSucc) = 0 := by
      have h1 : (fun i : Fin 14 => y i.castSucc) ᵥ* UP = 0 := by
        funext j
        have := hsplit j
        rw [hlast, mul_zero, add_zero] at this
        rw [Pi.zero_apply, ← this]
        change ∑ i, y i.castSucc * UP i j = _
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have h2 : (fun i : Fin 14 => y i.castSucc) ᵥ* (M_sS S).submatrix P P = 0 := by
        rw [hMP, ← vecMul_vecMul, h1, zero_vecMul]
      by_contra hne
      exact hD (Matrix.exists_vecMul_eq_zero_iff.mp ⟨_, hne, h2⟩)
    apply hy0
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact hlast
    · exact congrFun hrest i
  let cof : Fin 15 → ℤ := fun j =>
    (-1) ^ ((Fin.last 14 : ℕ) + (j : ℕ)) *
      ((F 0).submatrix (Fin.last 14).succAbove j.succAbove).det
  have hlin : ∀ r, (F r).det = ∑ j, r j * cof j := by
    intro r
    rw [det_succ_row (F r) (Fin.last 14)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : (F r).submatrix (Fin.last 14).succAbove j.succAbove =
        (F 0).submatrix (Fin.last 14).succAbove j.succAbove := by
      ext a b
      simp only [submatrix_apply, Fin.succAbove_last, hFcast]
    rw [hFlast, hsub]
    simp only [cof]
    ring
  obtain ⟨x, hx⟩ : ∃ x, (F (U x)).det ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hzdet
    have hz' : z = (z ᵥ* V) ᵥ* U := by rw [vecMul_vecMul, hVU, vecMul_one]
    have hUc : U *ᵥ cof = 0 := by
      funext x
      have := hall x
      rw [hlin] at this
      exact this
    have : z ⬝ᵥ cof = 0 := by
      rw [hz', ← dotProduct_mulVec, hUc, dotProduct_zero]
    rw [hlin]
    exact this
  refine ⟨x, ?_⟩
  let P' : Fin 15 → Fin 42 := Sum.elim P (fun _ : Fin 1 => x) ∘ (finSumFinEquiv (m := 14) (n := 1)).symm
  have hsubU : U.submatrix P' id = F (U x) := by
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have e : (finSumFinEquiv (m := 14) (n := 1)).symm (Fin.last 14) = Sum.inr 0 := by decide
      rw [hFlast]
      simp only [submatrix_apply, P', Function.comp, e, Sum.elim_inr, id_eq]
    · have e : (finSumFinEquiv (m := 14) (n := 1)).symm i.castSucc = Sum.inl i :=
        finSumFinEquiv_symm_apply_castAdd i
      rw [hFcast, hUP]
      simp only [submatrix_apply, P', Function.comp, e, Sum.elim_inl, id_eq]
  have hdet' : ((M_sS S).submatrix P' P').det = W.det * (F (U x)).det ^ 2 := by
    conv_lhs => rw [hM]
    rw [submatrix_mul_three, det_mul, det_mul, det_transpose, hsubU]
    ring
  have hne : ((M_sS S).submatrix P' P').det ≠ 0 := by
    rw [hdet', hW]
    exact mul_ne_zero (by positivity) (pow_ne_zero 2 hx)
  have hre : ((M_sS S).submatrix P' P').det =
      ((M_sS S).submatrix (Sum.elim P (fun _ : Fin 1 => x))
        (Sum.elim P (fun _ : Fin 1 => x))).det :=
    det_submatrix_equiv_self (finSumFinEquiv (m := 14) (n := 1)).symm
      ((M_sS S).submatrix (Sum.elim P (fun _ : Fin 1 => x)) (Sum.elim P (fun _ : Fin 1 => x)))
  rwa [hre] at hne

/-- **Corank 1.**  For every nonsingular 14-pivot, `I_7 ⊥ M_sS|_{P,P} ⊥ ⟨det M_sS|_{P,P}⟩` has the
    `W15` data. -/
theorem pivot14_hasW15Data {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 14 → Fin 42) (hD : ((M_sS S).submatrix P P).det ≠ 0) :
    HasW15Data (MsSHasseW15.plusI7 (fromBlocks (toQ ((M_sS S).submatrix P P)) 0 0
      (diagonal fun _ : Fin 1 => (((M_sS S).submatrix P P).det : ℚ)))) := by
  obtain ⟨x, hx⟩ := exists_pivot15_extension h P hD
  obtain ⟨R, hR⟩ : ∃ R : Fin 14 ⊕ Fin 1 → Fin 42, R = Sum.elim P (fun _ => x) := ⟨_, rfl⟩
  rw [← hR] at hx
  let e := (finSumFinEquiv (m := 14) (n := 1)).symm
  have hre : ((M_sS S).submatrix (R ∘ e) (R ∘ e)).det = ((M_sS S).submatrix R R).det :=
    det_submatrix_equiv_self e ((M_sS S).submatrix R R)
  have hP' : ((M_sS S).submatrix (R ∘ e) (R ∘ e)).det ≠ 0 := by rw [hre]; exact hx
  obtain ⟨k, hk⟩ := msS_minor_isSquare h (R ∘ e)
  rw [hre] at hk
  have hcast : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℤ),
      (toQ X).det = (X.det : ℚ) := fun X => (RingHom.map_det (Int.castRingHom ℚ) X).symm
  let B := toQ ((M_sS S).submatrix R R)
  have hB11 : B.toBlocks₁₁ = toQ ((M_sS S).submatrix P P) := by
    ext i j; simp [B, hR, toBlocks₁₁]
  have hBs : Bᵀ = B := by
    have hs : ((M_sS S).submatrix R R)ᵀ = (M_sS S).submatrix R R := by
      rw [transpose_submatrix, M_sS_symm h]
    simp only [B, toQ, ← transpose_map, hs]
  have hA : B.toBlocks₁₁.det ≠ 0 := by
    rw [hB11, hcast]; exact_mod_cast hD
  have hk0 : (k : ℚ) ≠ 0 := by
    intro e0
    apply hx
    rw [hk, show k = 0 by exact_mod_cast e0]
    ring
  have hBk : B.det = (k : ℚ) ^ 2 := by
    change (toQ ((M_sS S).submatrix R R)).det = _
    rw [hcast, hk]; push_cast; rfl
  have hbord := isCongr_border B hBs hA k hk0 hBk
  rw [hB11, hcast] at hbord
  have hidx : IsCongr (toQ ((M_sS S).submatrix (R ∘ e) (R ∘ e))) B := by
    refine isCongr_of_det e _ _ ((1 : Matrix (Fin (14 + 1)) (Fin (14 + 1)) ℚ).submatrix e.symm id)
      ?_ (by change (toQ ((M_sS S).submatrix R R)).det ≠ 0; rw [hcast]; exact_mod_cast hx)
    ext a b
    simp only [mul_apply, transpose_apply, submatrix_apply, id_eq, one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp [B, Function.comp]
  have h15 := pivot15_hasW15Data h (R ∘ e) hP'
  obtain ⟨d, hd, hc, rest⟩ := h15
  exact ⟨d, hd, ((hidx.trans hbord).plusI7).symm.trans hc, rest⟩

end MsSHasseW15
end ConwayLattice

#print axioms ConwayLattice.MsSHasseW15.rank22_diag_two_adic
#print axioms ConwayLattice.MsSHasseW15.rank22_integral_congr
#print axioms ConwayLattice.MsSHasseW15.rank22_congr_pivot
#print axioms ConwayLattice.MsSHasseW15.rank22_hasW15Data
#print axioms ConwayLattice.MsSHasseW15.pivot15_hasW15Data
#print axioms ConwayLattice.MsSHasseW15.exists_pivot15_extension
#print axioms ConwayLattice.MsSHasseW15.pivot14_hasW15Data
