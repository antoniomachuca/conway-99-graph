/-
  ConwayLattice/ConwayLattice/R00CVArith.lean

  Wave 7, Track C (Criterion 3 for the Run 2 rules of engine2_d1_v5b).  Elementary algebra
  behind three arithmetic steps of the C++ code.  Nothing here refers to `QuotientSystem`;
  the bridge to the R13 theorems is `R00CVSchurBridge.lean`, the code correspondence is
  scratch/r00_wave7_20261205/trackC_crit3/PROOFS.md §3-§5.

  Item 5 (Hensel inversion, `hensel_lift_inv`, v5b 750-781):
  * `newton_ring`: in any ring, B X = 1 + d gives B (X (2 - B X)) = 1 - d d.
  * `newton_step_reduced`: if B X = 1 + m E and k ∣ m², then
    B (X ((2 - B X) + k F) + k F') = 1 + k E' for some E'.  With (m, k) = (7, 49) and
    (49, 343) this covers the two Newton steps including the code's reductions of the
    intermediate matrices mod 49 and mod 343 (any F, F').
  * `right_inv_of_left_inv_mod`: X B = 1 + N E over ℤ gives B X = 1 + N E' (a left inverse
    mod N is a right inverse mod N; Gauss-Jordan returns a left inverse mod 7).

  Item 4 (Schur normalisation):
  * `adjugate_congr`: A X = 1 + m E gives adj A = det A • X - m • (adj A * E).
  * `schur_congr`: det A · M_xy - c_xᵀ adj(A) c_y ≡ det A · (M_xy - c_xᵀ X c_y) (mod m).
  * `dvd_pow_iff_of_congr`: if 7^k ∣ T - D s with 7 ∤ D and j ≤ k, then 7^j ∣ s ↔ 7^j ∣ T.
  * `div7_congr`: if 7^(k+1) ∣ T - D s, 7 ∣ s and 7 ∣ T, then 7^k ∣ T/7 - D (s/7).
  * `qr_scale_zmod7`, `minor2_scale`, `det3_scale`: scaling by a unit keeps the class of a
    2 × 2 minor in {0, 1, 2, 4} and the vanishing of a 3 × 3 determinant mod 7.

  Item 3 (rank-11 border identity, `r13_border_fast`, v5b 1977-2000):
  * `det_border`: det [[A, B], [Bᵀ, D]] = det A · det (D - Bᵀ A⁻¹ B) for det A a unit.
  * `schur00_zero_of_det1_zero`: a vanishing (r+1)-border determinant forces the 1 × 1 Schur
    entry α - bᵀ A⁻¹ b to vanish.
  * `det_border2_isotropic`: for a 2 × 2 Schur block [[0, u], [u, w]],
    det [[A, B], [Bᵀ, D]] = -(u²) · det A.
  * `neg_sq_mul_qr_nonsquare`: over ZMod 7, u ≠ 0 and d ∈ {1, 2, 4} give -(u²) d ∈ {3, 5, 6}.

  Status: each theorem is PROVED with the axiom set printed by the `#print axioms` lines at
  the end of the file (recorded in the Track C REPORT.md).
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace ConwayLattice
namespace R00CVArith

open Matrix

/-! ## Item 5: Newton–Hensel inversion -/

/-- One Newton step in any ring. -/
theorem newton_ring {R : Type*} [Ring R] (B X d : R) (h : B * X = 1 + d) :
    B * (X * (2 - B * X)) = 1 - d * d := by
  rw [← mul_assoc, h]
  noncomm_ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Newton step over ℤ with arbitrary reductions modulo `k` of the two intermediate
    matrices, where `k ∣ m²`. -/
theorem newton_step_reduced (B X E F F' : Matrix n n ℤ) (m k : ℤ) (hk : k ∣ m * m)
    (h : B * X = 1 + m • E) :
    ∃ E' : Matrix n n ℤ, B * (X * ((2 - B * X) + k • F) + k • F') = 1 + k • E' := by
  obtain ⟨t, ht⟩ := hk
  have hN := newton_ring B X (m • E) h
  refine ⟨-(t • (E * E)) + (B * X) * F + B * F', ?_⟩
  have e1 : B * (X * ((2 - B * X) + k • F) + k • F') =
      B * (X * (2 - B * X)) + k • ((B * X) * F) + k • (B * F') := by
    rw [mul_add, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have hEE : m • E * m • E = k • t • (E * E) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ht, mul_smul]
  rw [e1, hN, hEE, smul_add, smul_add, smul_neg]
  generalize k • t • (E * E) = y
  generalize k • (B * X * F) = y1
  generalize k • (B * F') = y2
  abel

/-- Two-sidedness modulo `N`: a left inverse of `B` modulo `N` is a right inverse modulo `N`. -/
theorem right_inv_of_left_inv_mod (B X E : Matrix n n ℤ) (N : ℕ)
    (h : X * B = 1 + (N : ℤ) • E) : ∃ E' : Matrix n n ℤ, B * X = 1 + (N : ℤ) • E' := by
  let f : ℤ →+* ZMod N := Int.castRingHom (ZMod N)
  have hl : X.map f * B.map f = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_add f (map_add f),
      Matrix.map_one _ (map_zero f) (map_one f)]
    have : ((N : ℤ) • E).map f = 0 := by
      ext i j
      show f (((N : ℤ) • E) i j) = 0
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [this, add_zero]
  have hr : B.map f * X.map f = 1 := mul_eq_one_comm.mp hl
  have hdvd : ∀ i j, (N : ℤ) ∣ (B * X - 1) i j := by
    intro i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
    have := congrFun (congrFun hr i) j
    rw [← Matrix.map_mul] at this
    have h2 : ((B * X - 1) i j : ZMod N) = (B * X).map f i j - (1 : Matrix n n (ZMod N)) i j := by
      rw [Matrix.sub_apply, Int.cast_sub]
      congr 1
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
    rw [h2, this, sub_self]
  refine ⟨Matrix.of fun i j => (B * X - 1) i j / (N : ℤ), ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' (hdvd i j), Matrix.sub_apply]
  ring

/-! ## Item 4: Schur normalisation -/

/-- `A X = 1 + m E` gives `adj A = det A • X - m • (adj A * E)`. -/
theorem adjugate_congr (A X E : Matrix n n ℤ) (m : ℤ) (h : A * X = 1 + m • E) :
    A.adjugate = A.det • X - m • (A.adjugate * E) := by
  have e : A.adjugate = A.adjugate * (A * X) - m • (A.adjugate * E) := by
    rw [h, mul_add, Matrix.mul_one, Matrix.mul_smul]
    abel
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at e
  exact e

/-- The scaled Schur entry of the Lean theorems is congruent modulo `m` to `det A` times the
    code's Schur entry computed with an inverse `X` of `A` modulo `m`. -/
theorem schur_congr (A X E : Matrix n n ℤ) (m : ℤ) (h : A * X = 1 + m • E)
    (Mxy : ℤ) (cx cy : n → ℤ) :
    m ∣ (A.det * Mxy - cx ⬝ᵥ A.adjugate.mulVec cy) - A.det * (Mxy - cx ⬝ᵥ X.mulVec cy) := by
  rw [adjugate_congr A X E m h]
  refine ⟨cx ⬝ᵥ (A.adjugate * E).mulVec cy, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem prime_seven_int : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_seven

theorem coprime_pow_seven (j : ℕ) {D : ℤ} (hD : ¬ (7 : ℤ) ∣ D) : IsCoprime ((7 : ℤ) ^ j) D :=
  ((Irreducible.coprime_iff_not_dvd prime_seven_int.irreducible).mpr hD).pow_left

/-- A congruence `T ≡ D s (mod 7^k)` with `7 ∤ D` preserves divisibility by `7^j`, `j ≤ k`. -/
theorem dvd_pow_iff_of_congr {D s T : ℤ} {j k : ℕ} (hjk : j ≤ k) (hD : ¬ (7 : ℤ) ∣ D)
    (hc : (7 : ℤ) ^ k ∣ T - D * s) : (7 : ℤ) ^ j ∣ s ↔ (7 : ℤ) ^ j ∣ T := by
  have hc' : (7 : ℤ) ^ j ∣ T - D * s := (pow_dvd_pow 7 hjk).trans hc
  constructor
  · intro hs
    have : (7 : ℤ) ^ j ∣ (T - D * s) + D * s := dvd_add hc' (dvd_mul_of_dvd_right hs D)
    simpa using this
  · intro hT
    have hDs : (7 : ℤ) ^ j ∣ D * s := by
      have : (7 : ℤ) ^ j ∣ T - (T - D * s) := dvd_sub hT hc'
      simpa using this
    exact (coprime_pow_seven j hD).dvd_of_dvd_mul_left hDs

/-- Dividing a congruence modulo `7^(k+1)` by 7. -/
theorem div7_congr {D s T : ℤ} {k : ℕ} (hc : (7 : ℤ) ^ (k + 1) ∣ T - D * s)
    (hs : (7 : ℤ) ∣ s) (hT : (7 : ℤ) ∣ T) : (7 : ℤ) ^ k ∣ T / 7 - D * (s / 7) := by
  obtain ⟨σ, rfl⟩ := hs
  obtain ⟨τ, rfl⟩ := hT
  rw [Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [pow_succ] at hc
  have e : 7 * τ - D * (7 * σ) = (τ - D * σ) * 7 := by ring
  rw [e] at hc
  exact (mul_dvd_mul_iff_right (by norm_num : (7 : ℤ) ≠ 0)).mp hc

/-- Over ZMod 7, multiplying by a nonzero square keeps the class {0, 1, 2, 4}. -/
theorem qr_scale_zmod7 : ∀ d m : ZMod 7, d ≠ 0 →
    (d * d * m = 0 ∨ d * d * m = 1 ∨ d * d * m = 2 ∨ d * d * m = 4) →
    (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4) := by decide

/-- A 2 × 2 minor of a matrix scaled entrywise by `d`. -/
theorem minor2_scale {R : Type*} [CommRing R] (d a b c : R) :
    (d * a) * (d * c) - (d * b) * (d * b) = d * d * (a * c - b * b) := by ring

/-- A 3 × 3 determinant of a matrix scaled entrywise by a unit `d` of a field vanishes iff
    the original one does. -/
theorem det3_scale {K : Type*} [Field K] (d : K) (hd : d ≠ 0) (N : Matrix (Fin 3) (Fin 3) K) :
    (d • N).det = 0 ↔ N.det = 0 := by
  rw [Matrix.det_smul, Fintype.card_fin]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hd)
  · intro h
    rw [h, mul_zero]

/-! ## Item 3: border determinants and the rank-11 identity -/

variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Schur determinant formula for a symmetric border. -/
theorem det_border (A : Matrix n n K) (B : Matrix n κ K) (D : Matrix κ κ K)
    (hA : A.det ≠ 0) :
    (Matrix.fromBlocks A B Bᵀ D).det = A.det * (D - Bᵀ * A⁻¹ * B).det := by
  let _ := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-- If the one-step border of `A` (by a column `b` and corner `α`) is singular, the Schur
    entry `α - bᵀ A⁻¹ b` vanishes. -/
theorem schur00_zero_of_det1_zero (A : Matrix n n K) (b : Matrix n (Fin 1) K)
    (α : Matrix (Fin 1) (Fin 1) K) (hA : A.det ≠ 0)
    (h0 : (Matrix.fromBlocks A b bᵀ α).det = 0) : (α - bᵀ * A⁻¹ * b) 0 0 = 0 := by
  rw [det_border A b α hA, Matrix.det_unique (α - bᵀ * A⁻¹ * b)] at h0
  exact (mul_eq_zero.mp h0).resolve_left hA

/-- Rank-11 identity: if the 2 × 2 Schur block is `[[0, u], [u, w]]`, the bordered
    determinant is `-(u²) det A`. -/
theorem det_border2_isotropic (A : Matrix n n K) (B : Matrix n (Fin 2) K)
    (D : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0) (u w : K)
    (h00 : (D - Bᵀ * A⁻¹ * B) 0 0 = 0) (h01 : (D - Bᵀ * A⁻¹ * B) 0 1 = u)
    (h10 : (D - Bᵀ * A⁻¹ * B) 1 0 = u) (h11 : (D - Bᵀ * A⁻¹ * B) 1 1 = w) :
    (Matrix.fromBlocks A B Bᵀ D).det = -(u * u) * A.det := by
  rw [det_border A B D hA, Matrix.det_fin_two, h00, h01, h10, h11]
  ring

/-- Over ZMod 7: `u ≠ 0` and `d ∈ {1, 2, 4}` give `-(u²) d ∈ {3, 5, 6}` (−1 is a
    non-square mod 7). -/
theorem neg_sq_mul_qr_nonsquare : ∀ u d : ZMod 7, u ≠ 0 → (d = 1 ∨ d = 2 ∨ d = 4) →
    (-(u * u) * d = 3 ∨ -(u * u) * d = 5 ∨ -(u * u) * d = 6) := by decide

/-- Rank-12 border: with Schur entry `s`, the bordered determinant is `det A · s`. -/
theorem det_border1 (A : Matrix n n K) (b : Matrix n (Fin 1) K)
    (α : Matrix (Fin 1) (Fin 1) K) (hA : A.det ≠ 0) :
    (Matrix.fromBlocks A b bᵀ α).det = A.det * (α - bᵀ * A⁻¹ * b) 0 0 := by
  rw [det_border A b α hA, Matrix.det_unique (α - bᵀ * A⁻¹ * b)]
  rfl

end R00CVArith
end ConwayLattice

#print axioms ConwayLattice.R00CVArith.newton_ring
#print axioms ConwayLattice.R00CVArith.newton_step_reduced
#print axioms ConwayLattice.R00CVArith.right_inv_of_left_inv_mod
#print axioms ConwayLattice.R00CVArith.adjugate_congr
#print axioms ConwayLattice.R00CVArith.schur_congr
#print axioms ConwayLattice.R00CVArith.prime_seven_int
#print axioms ConwayLattice.R00CVArith.coprime_pow_seven
#print axioms ConwayLattice.R00CVArith.dvd_pow_iff_of_congr
#print axioms ConwayLattice.R00CVArith.div7_congr
#print axioms ConwayLattice.R00CVArith.qr_scale_zmod7
#print axioms ConwayLattice.R00CVArith.minor2_scale
#print axioms ConwayLattice.R00CVArith.det3_scale
#print axioms ConwayLattice.R00CVArith.det_border
#print axioms ConwayLattice.R00CVArith.schur00_zero_of_det1_zero
#print axioms ConwayLattice.R00CVArith.det_border2_isotropic
#print axioms ConwayLattice.R00CVArith.neg_sq_mul_qr_nonsquare
#print axioms ConwayLattice.R00CVArith.det_border1
