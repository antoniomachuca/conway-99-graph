/-
  ConwayLattice/ConwayLattice/R00CVSchurBridge.lean

  Wave 7, Track C (Criterion 3 for the Run 2 rules of engine2_d1_v5b).  Bridges from the
  quantities the C++ code computes to the R13 / Leg49 / Rank2_49 / Val7_Odd theorems of
  `R13Bridge` and `R13Downstream` (M8, M9), on `QuotientSystem`.

  The code (`build_f7`, `hensel_border`, v5b 1786-2160) works with an integer matrix `X` that
  inverts the pivot block `M_P` modulo 49 (rank 12) or 343 (rank 13), see `R00CVArith`
  (item 5), and with the code Schur entry
      codeSchur S P X x y = M_sS(x, y) - c_xᵀ X c_y,   c_x i = M_sS(P i, x).
  The Lean theorems are stated for schurEntry = det(M_P) M_sS(x, y) - c_xᵀ adj(M_P) c_y.

  Item 4:
  * `schurEntry_congr`, `schurEntry12_congr`: 7^k ∣ schurEntry - det(M_P) · codeSchur.
  * `code_leg49_r13`, `code_rank2_49_r13`, `code_val7_diag_r13`, `code_val7_pair_r13`
    (rank 13) and `code_leg49_r12`, `code_rank2_49_r12` (rank 12): the code's rejection
    conditions, computed from codeSchur, never hold on a `QuotientSystem`.
  Item 3 (rule 17, `r13_border_fast`):
  * `no_nonsingular_principal`: no principal minor of size ≥ 14 of M_sS is nonzero mod 7.
  * `border_blocks`: the principal submatrix on `Sum.elim P extra` is a symmetric block matrix.
  * `r11_border_reject`: rank-11 parent, square det(M_P), isotropic 2 × 2 Schur block with
    u ≠ 0 (the code's kernel test `acc % 7 ≠ 0`): impossible.
  * `r12_border_reject_nonsq`: rank-12 parent, nonzero Schur entry s with det(M_P) · s a
    non-square: impossible.
  * `r12_kernel_reject`, `r13_kernel_reject`, `r13_schur_nonzero_reject`: a 2 × 2 Schur
    block with u ≠ 0 over a 12- or 13-pivot, or a nonzero Schur entry over a 13-pivot, gives a
    nonsingular principal minor of size ≥ 14: impossible.
  * `r13_parent_nonsq_reject`: a 13-pivot with non-square determinant: impossible.

  The code correspondence (which code variable is which Lean term) is written in
  scratch/r00_wave7_20261205/trackC_crit3/PROOFS.md §3-§4.  No theorem here excludes a
  `QuotientSystem`; r00 and hZ2 stay PENDING.

  Status: each theorem is PROVED with the axiom set printed by the `#print axioms` lines at
  the end of the file (recorded in the Track C REPORT.md).
-/
import ConwayLattice.R13Downstream
import ConwayLattice.R00CVArith
import Mathlib.Tactic.IntervalCases

namespace ConwayLattice
namespace R00CVSchurBridge

open Matrix ConwayLattice.R13Bridge ConwayLattice.R13Oddity ConwayLattice.R13Downstream
open ConwayLattice.R00CVArith
open Matrix99.Z2Quotient (QuotientSystem)

variable {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}

/-! ## Generic helpers -/

theorem det_map_cast {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    (M.map (Int.cast : ℤ → ZMod 7)).det = ((M.det : ℤ) : ZMod 7) := by
  rw [show M.map (Int.cast : ℤ → ZMod 7) = (Int.castRingHom (ZMod 7)).mapMatrix M from rfl,
    ← RingHom.map_det]
  rfl

theorem not_dvd_of_det_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (h : (M.map (Int.cast : ℤ → ZMod 7)).det ≠ 0) : ¬ (7 : ℤ) ∣ M.det := by
  intro hd
  apply h
  rw [det_map_cast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd

theorem cast_eq_of_dvd_sub {a b : ℤ} (h : (7 : ℤ) ∣ a - b) : (a : ZMod 7) = (b : ZMod 7) := by
  have h0 : ((a - b : ℤ) : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h
  rw [Int.cast_sub, sub_eq_zero] at h0
  exact h0

theorem mod7_class (x : ℤ) :
    (x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4) ↔
      ((x : ZMod 7) = 0 ∨ (x : ZMod 7) = 1 ∨ (x : ZMod 7) = 2 ∨ (x : ZMod 7) = 4) := by
  have hr : (x : ZMod 7) = ((x % 7 : ℤ) : ZMod 7) := by
    have := ZMod.intCast_mod x 7
    norm_num at this
    exact this.symm
  rw [hr]
  have h0 : 0 ≤ x % 7 := Int.emod_nonneg x (by norm_num)
  have h1 : x % 7 < 7 := Int.emod_lt_of_pos x (by norm_num)
  generalize x % 7 = r at *
  interval_cases r <;> decide

/-! ## The code Schur entry -/

/-- The code's Schur entry for a pivot `P` and an integer matrix `X` (an inverse of `M_P`
    modulo 49 or 343). -/
def codeSchur {r : ℕ} (S : Fin 42 → Fin 42 → ℤ) (P : Fin r → Fin 42)
    (X : Matrix (Fin r) (Fin r) ℤ) (x y : Fin 42) : ℤ :=
  MsSMat S x y - (fun i => MsSMat S (P i) x) ⬝ᵥ X.mulVec (fun i => MsSMat S (P i) y)

theorem schurEntry_congr (P : Fin 13 → Fin 42) (X E : Matrix (Fin 13) (Fin 13) ℤ) (k : ℕ)
    (hX : (MsSMat S).submatrix P P * X = 1 + ((7 : ℤ) ^ k) • E) (x y : Fin 42) :
    (7 : ℤ) ^ k ∣ schurEntry S P x y - ((MsSMat S).submatrix P P).det * codeSchur S P X x y :=
  schur_congr _ X E _ hX _ _ _

theorem schurEntry12_congr (P : Fin 12 → Fin 42) (X E : Matrix (Fin 12) (Fin 12) ℤ) (k : ℕ)
    (hX : (MsSMat S).submatrix P P * X = 1 + ((7 : ℤ) ^ k) • E) (x y : Fin 42) :
    (7 : ℤ) ^ k ∣ schurEntry12 S P x y -
      ((MsSMat S).submatrix P P).det * codeSchur S P X x y :=
  schur_congr _ X E _ hX _ _ _

/-- From `7^2 ∣ T - D s`, `7 ∣ s`, `7 ∣ T`: `T/7 ≡ D (s/7)` in ZMod 7. -/
theorem div7_cast {D s T : ℤ} (hc : (7 : ℤ) ^ 2 ∣ T - D * s) (hs : (7 : ℤ) ∣ s)
    (hT : (7 : ℤ) ∣ T) : ((T / 7 : ℤ) : ZMod 7) = (D : ZMod 7) * ((s / 7 : ℤ) : ZMod 7) := by
  have h := div7_congr (k := 1) hc hs hT
  rw [pow_one] at h
  rw [cast_eq_of_dvd_sub h, Int.cast_mul]

/-! ## Rank 13: Leg49, Rank2_49, Val7_Odd on the code values -/

section R13

variable (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
  (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)

include h hP_det in
/-- At rank 13 every code Schur entry (computed with `X` inverting `M_P` mod 49) is ≡ 0 mod 7,
    and `J49 ≡ det(M_P) · (codeSchur / 7)` mod 7. -/
theorem code_r13_entry (X E : Matrix (Fin 13) (Fin 13) ℤ)
    (hX : (MsSMat S).submatrix P P * X = 1 + ((7 : ℤ) ^ 2) • E) (x y : Fin 42) :
    (7 : ℤ) ∣ codeSchur S P X x y ∧
      ((J49 S P x y : ℤ) : ZMod 7) =
        (((MsSMat S).submatrix P P).det : ZMod 7) * ((codeSchur S P X x y / 7 : ℤ) : ZMod 7) := by
  have hD := not_dvd_of_det_ne _ hP_det
  have hc := schurEntry_congr P X E 2 hX x y
  have hE : (7 : ℤ) ∣ schurEntry S P x y := schurEntry_dvd_seven h P hP_det x y
  have hs : (7 : ℤ) ∣ codeSchur S P X x y := by
    have := (dvd_pow_iff_of_congr (j := 1) (k := 2) (by norm_num) hD hc).mpr (by simpa using hE)
    simpa using this
  exact ⟨hs, div7_cast hc hs hE⟩

include h hP_det in
/-- Leg49 at rank 13 on the code values: the 2 × 2 minor of `codeSchur / 7` is in
    {0, 1, 2, 4} mod 7 (the code rejects only {3, 5, 6}). -/
theorem code_leg49_r13 (X E : Matrix (Fin 13) (Fin 13) ℤ)
    (hX : (MsSMat S).submatrix P P * X = 1 + ((7 : ℤ) ^ 2) • E) (o₁ o₂ : Fin 42) :
    let a := codeSchur S P X o₁ o₁ / 7
    let b := codeSchur S P X o₁ o₂ / 7
    let c := codeSchur S P X o₂ o₂ / 7
    (a * c - b * b) % 7 = 0 ∨ (a * c - b * b) % 7 = 1 ∨
    (a * c - b * b) % 7 = 2 ∨ (a * c - b * b) % 7 = 4 := by
  intro a b c
  have hr13 := rankMod7_eq_13_of_pivot13 h P hP_det
  have hL : (J49 S P o₁ o₁ * J49 S P o₂ o₂ - J49 S P o₁ o₂ * J49 S P o₁ o₂) % 7 = 0 ∨
      (J49 S P o₁ o₁ * J49 S P o₂ o₂ - J49 S P o₁ o₂ * J49 S P o₁ o₂) % 7 = 1 ∨
      (J49 S P o₁ o₁ * J49 S P o₂ o₂ - J49 S P o₁ o₂ * J49 S P o₁ o₂) % 7 = 2 ∨
      (J49 S P o₁ o₁ * J49 S P o₂ o₂ - J49 S P o₁ o₂ * J49 S P o₁ o₂) % 7 = 4 :=
    leg49_schur_det_qr7 h hr13 P hP_det o₁ o₂
  rw [mod7_class] at hL ⊢
  have e11 := (code_r13_entry h P hP_det X E hX o₁ o₁).2
  have e12 := (code_r13_entry h P hP_det X E hX o₁ o₂).2
  have e22 := (code_r13_entry h P hP_det X E hX o₂ o₂).2
  have hd : (((MsSMat S).submatrix P P).det : ZMod 7) ≠ 0 := by
    rw [← det_map_cast]; exact hP_det
  push_cast at hL ⊢
  rw [e11, e12, e22, minor2_scale] at hL
  exact qr_scale_zmod7 _ _ hd hL

include h hP_det in
/-- Rank2_49 at rank 13 on the code values: every 3 × 3 minor of `codeSchur / 7` vanishes
    mod 7. -/
theorem code_rank2_49_r13 (X E : Matrix (Fin 13) (Fin 13) ℤ)
    (hX : (MsSMat S).submatrix P P * X = 1 + ((7 : ℤ) ^ 2) • E) (rIdx cIdx : Fin 3 → Fin 42) :
    ((Matrix.of fun i j : Fin 3 => codeSchur S P X (rIdx i) (cIdx j) / 7).map
      (Int.cast : ℤ → ZMod 7)).det = 0 := by
  have hJ := r13_rank2_49_minor3_zero_mod7 h P hP_det rIdx cIdx
  have hd : (((MsSMat S).submatrix P P).det : ZMod 7) ≠ 0 := by
    rw [← det_map_cast]; exact hP_det
  have hm : (Matrix.of fun i j : Fin 3 => J49 S P (rIdx i) (cIdx j)).map (Int.cast : ℤ → ZMod 7) =
      (((MsSMat S).submatrix P P).det : ZMod 7) •
        (Matrix.of fun i j : Fin 3 => codeSchur S P X (rIdx i) (cIdx j) / 7).map
          (Int.cast : ℤ → ZMod 7) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact (code_r13_entry h P hP_det X E hX (rIdx i) (cIdx j)).2
  rw [hm] at hJ
  exact (det3_scale _ hd _).mp hJ

include h hP_det in
/-- Val7_Odd (diagonal) at rank 13 on the code values (`X` inverts `M_P` mod 343):
    49 ∣ codeSchur o o forces 343 ∣ codeSchur o o. -/
theorem code_val7_diag_r13 (X E : Matrix (Fin 13) (Fin 13) ℤ)
    (hX : (MsSMat S).submatrix P P * X = 1 + ((7 : ℤ) ^ 3) • E) (o : Fin 42)
    (h49 : (49 : ℤ) ∣ codeSchur S P X o o) : (343 : ℤ) ∣ codeSchur S P X o o := by
  have hD := not_dvd_of_det_ne _ hP_det
  have hc := schurEntry_congr P X E 3 hX o o
  have h2 : (7 : ℤ) ^ 2 ∣ codeSchur S P X o o := by norm_num; exact h49
  have hE2 := (dvd_pow_iff_of_congr (j := 2) (k := 3) (by norm_num) hD hc).mp h2
  have hE3 : (343 : ℤ) ∣ schurEntry S P o o :=
    r13_schur_val7_odd_diag_mod343 h P hP_det o (by norm_num at hE2; exact hE2)
  have h3 := (dvd_pow_iff_of_congr (j := 3) (k := 3) le_rfl hD hc).mpr (by norm_num; exact hE3)
  norm_num at h3
  exact h3

include h hP_det in
/-- Val7_Odd (pair, any coefficients) at rank 13 on the code values:
    49 ∣ a² s₁₁ + 2ab s₁₂ + b² s₂₂ forces 343 ∣ the same, s = codeSchur. -/
theorem code_val7_pair_r13 (X E : Matrix (Fin 13) (Fin 13) ℤ)
    (hX : (MsSMat S).submatrix P P * X = 1 + ((7 : ℤ) ^ 3) • E) (o₁ o₂ : Fin 42) (a b : ℤ)
    (h49 : (49 : ℤ) ∣ a * a * codeSchur S P X o₁ o₁ + 2 * a * b * codeSchur S P X o₁ o₂ +
      b * b * codeSchur S P X o₂ o₂) :
    (343 : ℤ) ∣ a * a * codeSchur S P X o₁ o₁ + 2 * a * b * codeSchur S P X o₁ o₂ +
      b * b * codeSchur S P X o₂ o₂ := by
  have hD := not_dvd_of_det_ne _ hP_det
  set D := ((MsSMat S).submatrix P P).det
  have c11 := schurEntry_congr P X E 3 hX o₁ o₁
  have c12 := schurEntry_congr P X E 3 hX o₁ o₂
  have c22 := schurEntry_congr P X E 3 hX o₂ o₂
  set qc := a * a * codeSchur S P X o₁ o₁ + 2 * a * b * codeSchur S P X o₁ o₂ +
      b * b * codeSchur S P X o₂ o₂
  set qE := a * a * schurEntry S P o₁ o₁ + 2 * a * b * schurEntry S P o₁ o₂ +
      b * b * schurEntry S P o₂ o₂ with hqE
  have hc : (7 : ℤ) ^ 3 ∣ qE - D * qc := by
    have e : qE - D * qc =
        a * a * (schurEntry S P o₁ o₁ - D * codeSchur S P X o₁ o₁) +
        2 * a * b * (schurEntry S P o₁ o₂ - D * codeSchur S P X o₁ o₂) +
        b * b * (schurEntry S P o₂ o₂ - D * codeSchur S P X o₂ o₂) := by
      rw [hqE]; ring
    rw [e]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right c11 _) (dvd_mul_of_dvd_right c12 _))
      (dvd_mul_of_dvd_right c22 _)
  have h7J : ∀ x y : Fin 42, 7 * J49 S P x y = schurEntry S P x y := fun x y =>
    Int.mul_ediv_cancel' (schurEntry_dvd_seven h P hP_det x y)
  have hJq : 7 * (J49 S P o₁ o₁ * a * a + 2 * J49 S P o₁ o₂ * a * b +
      J49 S P o₂ o₂ * b * b) = qE := by
    rw [hqE, ← h7J o₁ o₁, ← h7J o₁ o₂, ← h7J o₂ o₂]; ring
  have h2 : (7 : ℤ) ^ 2 ∣ qc := by norm_num; exact h49
  have hE2 := (dvd_pow_iff_of_congr (j := 2) (k := 3) (by norm_num) hD hc).mp h2
  have hE3 : (343 : ℤ) ∣ qE := by
    have := r13_schur_val7_odd_pair_mod343 h P hP_det o₁ o₂ a b
      (by rw [hJq]; norm_num at hE2; exact hE2)
    rw [hJq] at this
    exact this
  have h3 := (dvd_pow_iff_of_congr (j := 3) (k := 3) le_rfl hD hc).mpr (by norm_num; exact hE3)
  norm_num at h3
  exact h3

end R13

/-! ## Rank 12: Leg49, Rank2_49 on the code values -/

section R12

variable (h : QuotientSystem Q S) (P : Fin 12 → Fin 42)
  (hP_det : (((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)).det ≠ 0)

include hP_det in
theorem code_r12_entry (X E : Matrix (Fin 12) (Fin 12) ℤ)
    (hX : (MsSMat S).submatrix P P * X = 1 + ((7 : ℤ) ^ 2) • E) (x y : Fin 42)
    (hs : (7 : ℤ) ∣ codeSchur S P X x y) :
    (7 : ℤ) ∣ schurEntry12 S P x y ∧
      ((J49_12 S P x y : ℤ) : ZMod 7) =
        (((MsSMat S).submatrix P P).det : ZMod 7) * ((codeSchur S P X x y / 7 : ℤ) : ZMod 7) := by
  have hD := not_dvd_of_det_ne _ hP_det
  have hc := schurEntry12_congr P X E 2 hX x y
  have hE : (7 : ℤ) ∣ schurEntry12 S P x y := by
    have := (dvd_pow_iff_of_congr (j := 1) (k := 2) (by norm_num) hD hc).mp (by simpa using hs)
    simpa using this
  exact ⟨hE, div7_cast hc hs hE⟩

include h hP_det in
/-- Leg49 at rank 12 on the code values, for entries the code has checked to be ≡ 0 mod 7. -/
theorem code_leg49_r12 (X E : Matrix (Fin 12) (Fin 12) ℤ)
    (hX : (MsSMat S).submatrix P P * X = 1 + ((7 : ℤ) ^ 2) • E) (o₁ o₂ : Fin 42)
    (h11 : (7 : ℤ) ∣ codeSchur S P X o₁ o₁) (h12 : (7 : ℤ) ∣ codeSchur S P X o₁ o₂)
    (h22 : (7 : ℤ) ∣ codeSchur S P X o₂ o₂) :
    let a := codeSchur S P X o₁ o₁ / 7
    let b := codeSchur S P X o₁ o₂ / 7
    let c := codeSchur S P X o₂ o₂ / 7
    (a * c - b * b) % 7 = 0 ∨ (a * c - b * b) % 7 = 1 ∨
    (a * c - b * b) % 7 = 2 ∨ (a * c - b * b) % 7 = 4 := by
  intro a b c
  have e11 := code_r12_entry P hP_det X E hX o₁ o₁ h11
  have e12 := code_r12_entry P hP_det X E hX o₁ o₂ h12
  have e22 := code_r12_entry P hP_det X E hX o₂ o₂ h22
  have hL : (J49_12 S P o₁ o₁ * J49_12 S P o₂ o₂ - J49_12 S P o₁ o₂ * J49_12 S P o₁ o₂) % 7 = 0 ∨
      (J49_12 S P o₁ o₁ * J49_12 S P o₂ o₂ - J49_12 S P o₁ o₂ * J49_12 S P o₁ o₂) % 7 = 1 ∨
      (J49_12 S P o₁ o₁ * J49_12 S P o₂ o₂ - J49_12 S P o₁ o₂ * J49_12 S P o₁ o₂) % 7 = 2 ∨
      (J49_12 S P o₁ o₁ * J49_12 S P o₂ o₂ - J49_12 S P o₁ o₂ * J49_12 S P o₁ o₂) % 7 = 4 :=
    r12_leg49_schur_det_qr7 h P hP_det o₁ o₂ e11.1 e22.1
  rw [mod7_class] at hL ⊢
  have hd : (((MsSMat S).submatrix P P).det : ZMod 7) ≠ 0 := by
    rw [← det_map_cast]; exact hP_det
  push_cast at hL ⊢
  rw [e11.2, e12.2, e22.2, minor2_scale] at hL
  exact qr_scale_zmod7 _ _ hd hL

include h hP_det in
/-- Rank2_49 at rank 12 on the code values, for entries the code has checked to be ≡ 0 mod 7. -/
theorem code_rank2_49_r12 (X E : Matrix (Fin 12) (Fin 12) ℤ)
    (hX : (MsSMat S).submatrix P P * X = 1 + ((7 : ℤ) ^ 2) • E) (rIdx cIdx : Fin 3 → Fin 42)
    (hall : ∀ i j, (7 : ℤ) ∣ codeSchur S P X (rIdx i) (cIdx j))
    (hr : ∀ i, (7 : ℤ) ∣ codeSchur S P X (rIdx i) (rIdx i))
    (hc : ∀ j, (7 : ℤ) ∣ codeSchur S P X (cIdx j) (cIdx j)) :
    ((Matrix.of fun i j : Fin 3 => codeSchur S P X (rIdx i) (cIdx j) / 7).map
      (Int.cast : ℤ → ZMod 7)).det = 0 := by
  have hJ := r12_rank2_49_minor3_zero_mod7 h P hP_det rIdx cIdx
    (fun i => (code_r12_entry P hP_det X E hX _ _ (hr i)).1)
    (fun j => (code_r12_entry P hP_det X E hX _ _ (hc j)).1)
  have hd : (((MsSMat S).submatrix P P).det : ZMod 7) ≠ 0 := by
    rw [← det_map_cast]; exact hP_det
  have hm : (Matrix.of fun i j : Fin 3 => J49_12 S P (rIdx i) (cIdx j)).map
      (Int.cast : ℤ → ZMod 7) =
      (((MsSMat S).submatrix P P).det : ZMod 7) •
        (Matrix.of fun i j : Fin 3 => codeSchur S P X (rIdx i) (cIdx j) / 7).map
          (Int.cast : ℤ → ZMod 7) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact (code_r12_entry P hP_det X E hX (rIdx i) (cIdx j) (hall i j)).2
  rw [hm] at hJ
  exact (det3_scale _ hd _).mp hJ

end R12

/-! ## Item 3: the R13 border rules of `r13_border_fast` -/

include Q in
/-- No principal submatrix of size `m ≥ 14` of `M_sS` is nonsingular mod 7. -/
theorem no_nonsingular_principal (h : QuotientSystem Q S) {m : ℕ} (hm : 14 ≤ m)
    (idx : Fin m → Fin 42) :
    (((MsSMat S).submatrix idx idx).map (Int.cast : ℤ → ZMod 7)).det = 0 := by
  by_contra hdet
  let Mm : Matrix (Fin m) (Fin m) (ZMod 7) :=
    ((MsSMat S).submatrix idx idx).map (Int.cast : ℤ → ZMod 7)
  have hunit : IsUnit Mm.det := isUnit_iff_ne_zero.mpr hdet
  have hsurj : LinearMap.range (Matrix.mulVecLin Mm) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨Mm⁻¹.mulVec y, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mm hunit,
      Matrix.one_mulVec]
  have hrank : rankMod7 ((MsSMat S).submatrix idx idx) = m := by
    unfold rankMod7
    change Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin Mm)) = m
    rw [hsurj, finrank_top, Module.finrank_fin_fun]
  have hle := r13_principal_submatrix_rank_le h idx
  omega

/-- The principal submatrix of `M_sS` on `Sum.elim P extra`, mod 7. -/
def bordM {r t : ℕ} (S : Fin 42 → Fin 42 → ℤ) (P : Fin r → Fin 42) (extra : Fin t → Fin 42) :
    Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) (ZMod 7) :=
  ((MsSMat S).submatrix (Sum.elim P extra) (Sum.elim P extra)).map (Int.cast : ℤ → ZMod 7)

/-- Its blocks: `A = M_P`, `B` the columns of `extra` on `P`, `D` the corner. -/
def bordA {r : ℕ} (S : Fin 42 → Fin 42 → ℤ) (P : Fin r → Fin 42) :
    Matrix (Fin r) (Fin r) (ZMod 7) :=
  ((MsSMat S).submatrix P P).map (Int.cast : ℤ → ZMod 7)

def bordB {r t : ℕ} (S : Fin 42 → Fin 42 → ℤ) (P : Fin r → Fin 42) (extra : Fin t → Fin 42) :
    Matrix (Fin r) (Fin t) (ZMod 7) :=
  Matrix.of fun i j => ((MsSMat S (P i) (extra j) : ℤ) : ZMod 7)

def bordD {t : ℕ} (S : Fin 42 → Fin 42 → ℤ) (extra : Fin t → Fin 42) :
    Matrix (Fin t) (Fin t) (ZMod 7) :=
  ((MsSMat S).submatrix extra extra).map (Int.cast : ℤ → ZMod 7)

include Q in
theorem border_blocks (h : QuotientSystem Q S) {r t : ℕ} (P : Fin r → Fin 42)
    (extra : Fin t → Fin 42) :
    bordM S P extra = Matrix.fromBlocks (bordA S P) (bordB S P extra) (bordB S P extra)ᵀ
      (bordD S extra) := by
  have hsym := MsSMat_isSymm h
  have hMs : ∀ a b, MsSMat S a b = MsSMat S b a := fun a b => by
    have := congrFun (congrFun hsym.eq b) a
    simpa [Matrix.transpose_apply] using this
  ext (i | i) (j | j) <;>
    simp [bordM, bordA, bordB, bordD, Matrix.fromBlocks, Matrix.transpose_apply, hMs]

/-- The determinant of `bordM` equals that of the principal submatrix on the pivot
    `Sum.elim P extra ∘ finSumFinEquiv.symm : Fin (r + t) → Fin 42`. -/
theorem det_bordM {r t : ℕ} (S : Fin 42 → Fin 42 → ℤ) (P : Fin r → Fin 42)
    (extra : Fin t → Fin 42) :
    (((MsSMat S).submatrix (Sum.elim P extra ∘ finSumFinEquiv.symm)
      (Sum.elim P extra ∘ finSumFinEquiv.symm)).map (Int.cast : ℤ → ZMod 7)).det =
      (bordM S P extra).det := by
  have e : ((MsSMat S).submatrix (Sum.elim P extra ∘ finSumFinEquiv.symm)
      (Sum.elim P extra ∘ finSumFinEquiv.symm)).map (Int.cast : ℤ → ZMod 7) =
      (bordM S P extra).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j; rfl
  rw [e, Matrix.det_submatrix_equiv_self]

include Q in
/-- Rule 17, rank 11 (`r13_border_fast`, `f.rank == 11`): a pivot `P` of size 11 with
    `det M_P ∈ {1, 2, 4}`, a free orbit `f` and the new orbit `x` whose 2 × 2 Schur block is
    `[[0, u], [u, w]]` with `u ≠ 0` cannot occur.  (The code's kernel test computes
    `u = kᵀ c`; `0` in the corner is the rank-11 condition of the parent.) -/
theorem r11_border_reject (h : QuotientSystem Q S) (P : Fin 11 → Fin 42) (fx : Fin 2 → Fin 42)
    (hA : (bordA S P).det = 1 ∨ (bordA S P).det = 2 ∨ (bordA S P).det = 4) (u w : ZMod 7)
    (hu : u ≠ 0)
    (h00 : (bordD S fx - (bordB S P fx)ᵀ * (bordA S P)⁻¹ * bordB S P fx) 0 0 = 0)
    (h01 : (bordD S fx - (bordB S P fx)ᵀ * (bordA S P)⁻¹ * bordB S P fx) 0 1 = u)
    (h10 : (bordD S fx - (bordB S P fx)ᵀ * (bordA S P)⁻¹ * bordB S P fx) 1 0 = u)
    (h11 : (bordD S fx - (bordB S P fx)ᵀ * (bordA S P)⁻¹ * bordB S P fx) 1 1 = w) : False := by
  have hAne : (bordA S P).det ≠ 0 := by rcases hA with e | e | e <;> rw [e] <;> decide
  have hdet : (bordM S P fx).det = -(u * u) * (bordA S P).det := by
    rw [border_blocks h P fx]
    exact det_border2_isotropic _ _ _ hAne u w h00 h01 h10 h11
  have hns := neg_sq_mul_qr_nonsquare u _ hu hA
  let P13 : Fin 13 → Fin 42 := Sum.elim P fx ∘ (finSumFinEquiv (m := 11) (n := 2)).symm
  have hd13 : (((MsSMat S).submatrix P13 P13).map (Int.cast : ℤ → ZMod 7)).det =
      -(u * u) * (bordA S P).det := by
    rw [← hdet]; exact det_bordM S P fx
  have hne : (((MsSMat S).submatrix P13 P13).map (Int.cast : ℤ → ZMod 7)).det ≠ 0 := by
    rw [hd13]; rcases hns with e | e | e <;> rw [e] <;> decide
  have hr13 := rankMod7_eq_13_of_pivot13 h P13 hne
  have hchi := r13_leg_pivot_qr7 h hr13 P13 hne
  rw [hd13] at hchi
  rcases hns with e | e | e <;> rw [e] at hchi <;> exact absurd hchi (by decide)

include Q in
/-- Rule 17, rank 12, nonzero Schur entry (`schur != 0`): `det M_P · s` must be a square;
    a non-square cannot occur. -/
theorem r12_border_reject_nonsq (h : QuotientSystem Q S) (P : Fin 12 → Fin 42)
    (x : Fin 1 → Fin 42) (hAne : (bordA S P).det ≠ 0)
    (hns : (bordA S P).det * (bordD S x - (bordB S P x)ᵀ * (bordA S P)⁻¹ * bordB S P x) 0 0 = 3 ∨
      (bordA S P).det * (bordD S x - (bordB S P x)ᵀ * (bordA S P)⁻¹ * bordB S P x) 0 0 = 5 ∨
      (bordA S P).det * (bordD S x - (bordB S P x)ᵀ * (bordA S P)⁻¹ * bordB S P x) 0 0 = 6) :
    False := by
  have hdet : (bordM S P x).det =
      (bordA S P).det * (bordD S x - (bordB S P x)ᵀ * (bordA S P)⁻¹ * bordB S P x) 0 0 := by
    rw [border_blocks h P x]
    exact det_border1 _ _ _ hAne
  let P13 : Fin 13 → Fin 42 := Sum.elim P x ∘ (finSumFinEquiv (m := 12) (n := 1)).symm
  have hd13 : (((MsSMat S).submatrix P13 P13).map (Int.cast : ℤ → ZMod 7)).det =
      (bordM S P x).det := det_bordM S P x
  rw [hdet] at hd13
  have hne : (((MsSMat S).submatrix P13 P13).map (Int.cast : ℤ → ZMod 7)).det ≠ 0 := by
    rw [hd13]; rcases hns with e | e | e <;> rw [e] <;> decide
  have hr13 := rankMod7_eq_13_of_pivot13 h P13 hne
  have hchi := r13_leg_pivot_qr7 h hr13 P13 hne
  rw [hd13] at hchi
  rcases hns with e | e | e <;> rw [e] at hchi <;> exact absurd hchi (by decide)

include Q in
/-- Rule 17, kernel test at ranks 12 and 13 (`acc % 7 != 0`, "rank jumps by +2"): a 2 × 2
    Schur block `[[0, u], [u, w]]`, `u ≠ 0`, over a nonsingular pivot of size `r ≥ 12` cannot
    occur. -/
theorem kernel_reject (h : QuotientSystem Q S) {r : ℕ} (hr : 12 ≤ r) (P : Fin r → Fin 42)
    (fx : Fin 2 → Fin 42) (hAne : (bordA S P).det ≠ 0) (u w : ZMod 7) (hu : u ≠ 0)
    (h00 : (bordD S fx - (bordB S P fx)ᵀ * (bordA S P)⁻¹ * bordB S P fx) 0 0 = 0)
    (h01 : (bordD S fx - (bordB S P fx)ᵀ * (bordA S P)⁻¹ * bordB S P fx) 0 1 = u)
    (h10 : (bordD S fx - (bordB S P fx)ᵀ * (bordA S P)⁻¹ * bordB S P fx) 1 0 = u)
    (h11 : (bordD S fx - (bordB S P fx)ᵀ * (bordA S P)⁻¹ * bordB S P fx) 1 1 = w) : False := by
  have hdet : (bordM S P fx).det = -(u * u) * (bordA S P).det := by
    rw [border_blocks h P fx]
    exact det_border2_isotropic _ _ _ hAne u w h00 h01 h10 h11
  have hz := no_nonsingular_principal h (m := r + 2) (by omega)
    (Sum.elim P fx ∘ finSumFinEquiv.symm)
  rw [det_bordM, hdet] at hz
  have hu2 : u * u ≠ 0 := mul_ne_zero hu hu
  exact (mul_ne_zero (neg_ne_zero.mpr hu2) hAne) hz

include Q in
/-- Rule 17, rank 13, nonzero Schur entry (`r == 13`, `schur != 0`): cannot occur. -/
theorem r13_schur_nonzero_reject (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (x : Fin 1 → Fin 42) (hAne : (bordA S P).det ≠ 0)
    (hs : (bordD S x - (bordB S P x)ᵀ * (bordA S P)⁻¹ * bordB S P x) 0 0 ≠ 0) : False := by
  have hdet : (bordM S P x).det =
      (bordA S P).det * (bordD S x - (bordB S P x)ᵀ * (bordA S P)⁻¹ * bordB S P x) 0 0 := by
    rw [border_blocks h P x]
    exact det_border1 _ _ _ hAne
  have hz := no_nonsingular_principal h (m := 13 + 1) (by omega)
    (Sum.elim P x ∘ finSumFinEquiv.symm)
  rw [det_bordM, hdet] at hz
  exact (mul_ne_zero hAne hs) hz

include Q in
/-- Rule 17, rank-13 parent with non-square `det M_P` (`r == 13 && !qr7(det7)`): cannot occur. -/
theorem r13_parent_nonsq_reject (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hns : (bordA S P).det = 3 ∨ (bordA S P).det = 5 ∨ (bordA S P).det = 6) : False := by
  have hne : (bordA S P).det ≠ 0 := by rcases hns with e | e | e <;> rw [e] <;> decide
  have hr13 := rankMod7_eq_13_of_pivot13 h P hne
  have hchi := r13_leg_pivot_qr7 h hr13 P hne
  change chi7 (bordA S P).det = 1 at hchi
  rcases hns with e | e | e <;> rw [e] at hchi <;> exact absurd hchi (by decide)

end R00CVSchurBridge
end ConwayLattice

#print axioms ConwayLattice.R00CVSchurBridge.det_map_cast
#print axioms ConwayLattice.R00CVSchurBridge.not_dvd_of_det_ne
#print axioms ConwayLattice.R00CVSchurBridge.cast_eq_of_dvd_sub
#print axioms ConwayLattice.R00CVSchurBridge.mod7_class
#print axioms ConwayLattice.R00CVSchurBridge.schurEntry_congr
#print axioms ConwayLattice.R00CVSchurBridge.schurEntry12_congr
#print axioms ConwayLattice.R00CVSchurBridge.div7_cast
#print axioms ConwayLattice.R00CVSchurBridge.code_r13_entry
#print axioms ConwayLattice.R00CVSchurBridge.code_leg49_r13
#print axioms ConwayLattice.R00CVSchurBridge.code_rank2_49_r13
#print axioms ConwayLattice.R00CVSchurBridge.code_val7_diag_r13
#print axioms ConwayLattice.R00CVSchurBridge.code_val7_pair_r13
#print axioms ConwayLattice.R00CVSchurBridge.code_r12_entry
#print axioms ConwayLattice.R00CVSchurBridge.code_leg49_r12
#print axioms ConwayLattice.R00CVSchurBridge.code_rank2_49_r12
#print axioms ConwayLattice.R00CVSchurBridge.no_nonsingular_principal
#print axioms ConwayLattice.R00CVSchurBridge.border_blocks
#print axioms ConwayLattice.R00CVSchurBridge.det_bordM
#print axioms ConwayLattice.R00CVSchurBridge.r11_border_reject
#print axioms ConwayLattice.R00CVSchurBridge.r12_border_reject_nonsq
#print axioms ConwayLattice.R00CVSchurBridge.kernel_reject
#print axioms ConwayLattice.R00CVSchurBridge.r13_schur_nonzero_reject
#print axioms ConwayLattice.R00CVSchurBridge.r13_parent_nonsq_reject
