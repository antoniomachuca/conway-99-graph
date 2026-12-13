/-
  ConwayLattice/Full99MilgramW44.lean

  Involution-free global lattice, Double-Sided Milgram, and rational Hasse–Witt
  classification (`W44`) for ANY Conway 99-graph `A : Matrix99 Nat` satisfying
  `Matrix99.ConwayAdj A` — with ZERO automorphism or symmetry hypothesis.

  Main theorems (all directly from `Matrix99.ConwayAdj A`):
  1. `full99_double_sided_milgram` & `full99_double_sided_milgram_on_U`:
     Let `b = rankMod7 (M63 A) = rankMod7OnU A = rank_{F₇}((3I - A)|_{1⊥})`.
     Then `Even b ∧ 2 ≤ b ∧ b ≤ 42`.
     In particular `b = 0` and `b = 44` are both excluded (improving Brouwer–van Eijl's
     `b ≤ 44` upper bound by 2 via Milgram on the dual even lattice `G_N`).
  2. `full99_eigenlattice_w44`:
     The saturated rank-44 eigenlattice `G_L` of `ker_ℤ(A + 4I)` is even, positive definite,
     has exact integer square determinant `G_L.det = 9 * 7 ^ b = (3 * 7 ^ (b / 2)) ^ 2`, and
     every rational diagonalization `e` of `toQ G_L` satisfies `hasse p hp e = w15c p`
     (`-1` at `p = 2, 7` and `+1` at every other prime `p`), matching the rational invariants
     of `I_{42} ⊥ ⟨7, 7⟩` (`modelW44_invariants`).
  3. `full99_pivot44_det_isSquare`, `full99_pivot44_hasse`, &
     `full99_pivot44_leadingMinors_hasse`:
     For every `44 × 44` principal submatrix `M63|_{P, P}` of `M63 A = 27I - 9A + J = 63 E_{-4}`,
     its determinant is an exact integer square (`∃ k : ℤ, det = k ^ 2`); whenever nonsingular,
     all leading minors are nonzero and its Hasse invariant (and Bareiss leading-minor product)
     equals `w15c p` for every prime `p`.

  Scope & honesty:
  - These are unconditional necessary conditions on any `ConwayAdj A`. None of them constructs
    or refutes Conway's 99-graph (`ConwayAdj` existence remains PENDING).
  - `hilbertSym` is the formula-defined symbol of `BareissTelescoping.lean`; Hasse–Minkowski is
    not formalized, so `modelW44_invariants` certifies equality of positivity, square determinant,
    and Hasse invariants at all primes rather than rational congruence `IsCongr`.
  - Status: PROVED (classical), axioms `[propext, Classical.choice, Quot.sound]`,
    0 `sorry`, 0 project axioms.
-/

import Conway.Matrix
import ConwayLattice.SatKernel
import ConwayLattice.DiscriminantGroupMilgram
import ConwayLattice.R13Oddity
import ConwayLattice.R13QuadSumF7
import ConwayLattice.MsSHasse2Adic
import ConwayLattice.HilbertReciprocity
import ConwayLattice.HilbertReciprocityW15
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ConwayLattice
namespace Full99MilgramW44

open Matrix Finset Complex Real
open ConwayLattice.MsSHasseW15 (toQ IsCongr isCongr_of_det odd_unimodular_diagonalizes
  sum_diag_of_char hil2 hasse2 hasse2_eq_pow odd_sq_zmod8)
open ConwayLattice.HilbertWitt (w15c hasse hasseN hasseN_prime hilbertSym intRep
  hasse_congr_eq hasse_two_eq_hasse2 hasse_eq_one_of_not_dvd_det hasse_reciprocity_pos
  hasse_cons_one hasse_cons PosQ posQ_diagonal isCongr_reindex leadingMinor
  exists_diag_hasse_leadingMinors hilbertSym_mul_left hilbertSym_mul_right
  hilbertSym_mul_sq_left hilbertSym_mul_sq_right hilbertSym_one_left hilbertSym_one_right
  hilbertSym_symm hilbertSym_mul_self_eq_one)

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma toQ_mul {α β γ : Type*} [Fintype β] (A : Matrix α β ℤ) (B : Matrix β γ ℤ) :
    toQ (A * B) = toQ A * toQ B := Matrix.map_mul

private lemma toQ_smul {α β : Type*} (c : ℤ) (A : Matrix α β ℤ) :
    toQ (c • A) = (c : ℚ) • toQ A := by
  ext i j; simp [toQ]

private lemma toQ_one {α : Type*} [DecidableEq α] :
    toQ (1 : Matrix α α ℤ) = (1 : Matrix α α ℚ) := by
  ext i j; simp [toQ, Matrix.one_apply]

private lemma toQ_transpose {α β : Type*} (A : Matrix α β ℤ) :
    toQ Aᵀ = (toQ A)ᵀ := rfl

private lemma toQ_det {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℤ) :
    (toQ A).det = (A.det : ℚ) :=
  (RingHom.map_det (Int.castRingHom ℚ) A).symm

/-! ## Section 1. Integer Matrix Identities for `Matrix99.ConwayAdj A` -/

section BasicMatrix

/-- Integer adjacency matrix of `A : Matrix99 Nat`. -/
def AZ (A : Matrix99 Nat) : Matrix (Fin 99) (Fin 99) ℤ :=
  Matrix.of fun i j => (A i j : ℤ)

/-- `99 × 99` all-ones integer matrix `J`. -/
def J99 : Matrix (Fin 99) (Fin 99) ℤ :=
  Matrix.of fun _ _ => 1

/-- Scaled `-4`-eigenspace projector `M63 = 9 (3I - A) + J = 27I - 9A + J = 63 E_{-4}`. -/
def M63 (A : Matrix99 Nat) : Matrix (Fin 99) (Fin 99) ℤ :=
  (27 : ℤ) • (1 : Matrix (Fin 99) (Fin 99) ℤ) - (9 : ℤ) • AZ A + J99

/-- `F₇`-rank of an integer square matrix. -/
noncomputable def rankMod7 {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) : ℕ :=
  Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (M.map (Int.cast : ℤ → ZMod 7))))

/-- The hyperplane `U = {v : Fin 99 → ZMod 7 | ∑ i, v i = 0}` over `F₇`. -/
def UMod7 : Submodule (ZMod 7) (Fin 99 → ZMod 7) where
  carrier := {v | ∑ i : Fin 99, v i = 0}
  add_mem' {x y} hx hy := by
    change ∑ i : Fin 99, (x i + y i) = 0
    change ∑ i : Fin 99, x i = 0 at hx
    change ∑ i : Fin 99, y i = 0 at hy
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change ∑ i : Fin 99, c * x i = 0
    change ∑ i : Fin 99, x i = 0 at hx
    rw [← Finset.mul_sum, hx, mul_zero]

/-- `F₇`-rank of `(3I - A)` restricted to `U = 1⊥`. -/
noncomputable def rankMod7OnU (A : Matrix99 Nat) : ℕ :=
  Module.finrank (ZMod 7)
    (LinearMap.range
      ((Matrix.mulVecLin (((3 : ℤ) • (1 : Matrix (Fin 99) (Fin 99) ℤ) - AZ A).map
        (Int.cast : ℤ → ZMod 7))).domRestrict UMod7))

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (acc : ℕ) :
    l.foldl (fun a k => a + f k) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma mul99_eq_sum (A : Matrix99 Nat) (i j : Fin 99) :
    Matrix99.mul A A i j = ∑ k : Fin 99, A i k * A k j := by
  unfold Matrix99.mul
  rw [foldl_add_eq_sum, Nat.zero_add, Fin.sum_univ_def]

lemma AZ_diag_zero {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) (i : Fin 99) :
    AZ A i i = 0 := by
  simp [AZ, hA.1 i]

lemma AZ_isSymm {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) : (AZ A).IsSymm := by
  ext i j
  simp [AZ, hA.2.1 j i]

lemma AZ_sq_add {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) :
    AZ A * AZ A + AZ A = (12 : ℤ) • (1 : Matrix (Fin 99) (Fin 99) ℤ) + (2 : ℤ) • J99 := by
  ext i j
  have hnat := hA.2.2.2 i j
  rw [mul99_eq_sum] at hnat
  have hcast : ((∑ k : Fin 99, A i k * A k j) + A i j : ℤ) = (Matrix99.targetRHS i j : ℤ) := by
    exact_mod_cast hnat
  simp only [Matrix.add_apply, Matrix.mul_apply, AZ, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, J99, smul_eq_mul]
  have hsum : ∑ k : Fin 99, (A i k : ℤ) * (A k j : ℤ) =
      ((∑ k : Fin 99, A i k * A k j : ℕ) : ℤ) := by
    simp only [Nat.cast_sum, Nat.cast_mul]
  rw [hsum]
  have h2 : ((∑ k : Fin 99, A i k * A k j : ℕ) : ℤ) + (A i j : ℤ) =
      (Matrix99.targetRHS i j : ℤ) := by
    rw [← Nat.cast_add]; exact hcast
  rw [h2]
  unfold Matrix99.targetRHS Matrix99.add Matrix99.smul Matrix99.eye Matrix99.allOnes
  by_cases hij : i = j
  · subst hij
    have hbeq : (i.val == i.val) = true := beq_iff_eq.mpr rfl
    rw [if_pos rfl, if_pos hbeq]; norm_num
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hbeq : (i.val == j.val) = false := beq_false_of_ne hne
    rw [if_neg hij, if_neg (by rw [hbeq]; decide)]; norm_num

lemma AZ_row_sum {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) (i : Fin 99) :
    ∑ k : Fin 99, AZ A i k = 14 := by
  have h := congrFun (congrFun (AZ_sq_add hA) i) i
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    J99, Matrix.of_apply, smul_eq_mul, mul_one, AZ_diag_zero hA i, add_zero] at h
  have hsq : ∀ k : Fin 99, AZ A i k * AZ A k i = AZ A i k := by
    intro k
    have hsym : AZ A k i = AZ A i k := by simp [AZ, hA.2.1 k i]
    rw [hsym]
    rcases hA.2.2.1 i k with hk | hk <;> simp [AZ, hk]
  simp_rw [hsq] at h
  linarith

lemma AZ_mul_J99 {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) :
    AZ A * J99 = (14 : ℤ) • J99 := by
  ext i j
  simp only [Matrix.mul_apply, J99, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul,
    AZ_row_sum hA i]

lemma J99_mul_AZ {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) :
    J99 * AZ A = (14 : ℤ) • J99 := by
  have ht := congrArg Matrix.transpose (AZ_mul_J99 hA)
  have hJ : J99ᵀ = J99 := by ext i j; rfl
  rw [Matrix.transpose_mul, Matrix.transpose_smul, hJ, (AZ_isSymm hA).eq] at ht
  exact ht

lemma J99_sq : J99 * J99 = (99 : ℤ) • J99 := by
  ext i j
  simp [Matrix.mul_apply, J99]

lemma M63_isSymm {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) : (M63 A).IsSymm := by
  rw [Matrix.IsSymm, M63, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, (AZ_isSymm hA).eq]
  have hJ : J99ᵀ = J99 := by ext i j; rfl
  rw [hJ]

lemma M63_mul_J99 {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) : M63 A * J99 = 0 := by
  unfold M63
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    AZ_mul_J99 hA, J99_sq, smul_smul]
  ext i j
  simp [J99]

lemma J99_mul_M63 {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) : J99 * M63 A = 0 := by
  have ht := congrArg Matrix.transpose (M63_mul_J99 hA)
  have hJ : J99ᵀ = J99 := by ext i j; rfl
  rw [Matrix.transpose_mul, Matrix.transpose_zero, hJ, (M63_isSymm hA).eq] at ht
  exact ht

lemma M63_sq {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) :
    M63 A * M63 A = (63 : ℤ) • M63 A := by
  have hsq : AZ A * AZ A = (12 : ℤ) • (1 : Matrix (Fin 99) (Fin 99) ℤ) + (2 : ℤ) • J99 - AZ A :=
    eq_sub_of_add_eq (AZ_sq_add hA)
  have h1 : M63 A * M63 A =
      M63 A * ((27 : ℤ) • (1 : Matrix (Fin 99) (Fin 99) ℤ) - (9 : ℤ) • AZ A) := by
    conv_lhs => rhs; unfold M63
    rw [Matrix.mul_add, M63_mul_J99 hA, add_zero]
  rw [h1]
  unfold M63
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    J99_mul_AZ hA, hsq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, J99,
    Matrix.of_apply, smul_eq_mul]
  split_ifs <;> ring

lemma M63_trace {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) :
    (M63 A).trace = 44 * 63 := by
  simp only [Matrix.trace, Matrix.diag_apply, M63, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, J99, Matrix.of_apply, smul_eq_mul, mul_one,
    AZ_diag_zero hA, mul_zero, sub_zero]
  norm_num

/-- `rankMod7 (M63 A) = rankMod7OnU A`: on `F₇`, `M63` and `(3I - A)|_U` have the exact same range. -/
theorem rankMod7_M63_eq_rankMod7OnU {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) :
    rankMod7 (M63 A) = rankMod7OnU A := by
  unfold rankMod7 rankMod7OnU
  let M7 := (M63 A).map (Int.cast : ℤ → ZMod 7)
  let R7 := (((3 : ℤ) • (1 : Matrix (Fin 99) (Fin 99) ℤ) - AZ A)).map (Int.cast : ℤ → ZMod 7)
  have hM7_apply : ∀ (v : Fin 99 → ZMod 7) (i : Fin 99),
      (M7 *ᵥ v) i = 2 * (R7 *ᵥ v) i + ∑ j : Fin 99, v j := by
    intro v i
    simp only [M7, R7, M63, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, J99, Matrix.of_apply, smul_eq_mul,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h27 : (27 : ZMod 7) = 2 * 3 := by decide
    have h9 : (9 : ZMod 7) = 2 := by decide
    split_ifs <;> simp only [mul_one, mul_zero, Int.cast_zero, Int.cast_one, h27, h9] <;> ring
  have hM7_one : M7 *ᵥ (fun _ : Fin 99 => (1 : ZMod 7)) = 0 := by
    ext i
    have h := congrFun (congrFun (M63_mul_J99 hA) i) 0
    simp only [Matrix.mul_apply, J99, Matrix.of_apply, mul_one, Matrix.zero_apply] at h
    have h7 : ((∑ k : Fin 99, M63 A i k : ℤ) : ZMod 7) = 0 := by rw [h]; rfl
    simpa [M7, Matrix.mulVec, dotProduct] using h7
  have hrange : LinearMap.range (Matrix.mulVecLin M7) =
      LinearMap.range ((Matrix.mulVecLin R7).domRestrict UMod7) := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      let s : ZMod 7 := ∑ j : Fin 99, v j
      let u : Fin 99 → ZMod 7 := fun j => v j - s
      have huU : u ∈ UMod7 := by
        change ∑ j : Fin 99, (v j - s) = 0
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change s - ((99 : ℕ) : ZMod 7) * s = 0
        have h99 : ((99 : ℕ) : ZMod 7) = 1 := by decide
        rw [h99, one_mul, sub_self]
      refine ⟨⟨(2 : ZMod 7) • u, UMod7.smul_mem 2 huU⟩, ?_⟩
      ext i
      have hMu : M7 *ᵥ u = M7 *ᵥ v := by
        have hu_eq : u = v - s • (fun _ : Fin 99 => (1 : ZMod 7)) := by ext j; simp [u]
        rw [hu_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hM7_one, smul_zero, sub_zero]
      have hu_sum : ∑ j : Fin 99, u j = 0 := huU
      change (R7 *ᵥ ((2 : ZMod 7) • u)) i = (M7 *ᵥ v) i
      rw [← hMu, hM7_apply u i, hu_sum, add_zero, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    · rintro ⟨⟨u, huU⟩, rfl⟩
      refine ⟨(4 : ZMod 7) • u, ?_⟩
      ext i
      have h42 : (4 : ZMod 7) * 2 = 1 := by decide
      have hu_sum : ∑ j : Fin 99, u j = 0 := huU
      change (M7 *ᵥ ((4 : ZMod 7) • u)) i = (R7 *ᵥ u) i
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hM7_apply u i, hu_sum, add_zero,
        ← mul_assoc, h42, one_mul]
  rw [hrange]

end BasicMatrix

/-! ## Section 2. Unified Milgram Theorem for Rank-44 Even Lattices with `det = 9 · 7^e` -/

section UnifiedMilgram44

private noncomputable def zeta7 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

private lemma root7_zeta7 : ConwayLattice.R13Oddity.Root7 zeta7 := by
  have hpow : zeta7 ^ 7 = 1 := by
    unfold zeta7
    rw [← Complex.exp_nat_mul]
    have h : (7 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 7) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [h]
    exact Complex.exp_two_pi_mul_I
  have hne1 : zeta7 ≠ 1 := by
    intro h1
    unfold zeta7 at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn7 : (1 : ℂ) = 7 * (n : ℂ) := by
      have hmul := congrArg (· * 7) hn
      have h7 : (2 * (Real.pi : ℂ) * Complex.I / 7) * 7 = 2 * Real.pi * Complex.I := by field_simp
      rw [h7] at hmul
      have hmul' : 1 * (2 * (Real.pi : ℂ) * Complex.I) =
          (7 * (n : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
        linear_combination hmul
      exact mul_right_cancel₀ hpi hmul'
    have hZ : (1 : ℤ) = 7 * n := by exact_mod_cast hn7
    omega
  refine ⟨hpow, ?_⟩
  have hfac : (zeta7 - 1) * (1 + zeta7 + zeta7 ^ 2 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 5 + zeta7 ^ 6) =
      zeta7 ^ 7 - 1 := by ring
  rw [hpow, sub_self] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

private lemma exp_two_pi_I_div7_eq_e7 (m : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / 7) =
      ConwayLattice.R13Oddity.e7 zeta7 (m : ZMod 7) := by
  have hmod_nonneg : 0 ≤ m % 7 := Int.emod_nonneg m (by decide)
  have hmod_lt : m % 7 < 7 := Int.emod_lt_of_pos m (by decide)
  have hval : ((m : ZMod 7).val : ℤ) = m % 7 := by
    have h1 : (m : ZMod 7) = ((m % 7 : ℤ) : ZMod 7) := (ZMod.intCast_mod m 7).symm
    rw [h1]
    lift (m % 7) to ℕ using hmod_nonneg with r hr
    have hr7 : r < 7 := by omega
    rw [Int.cast_natCast, ZMod.val_natCast_of_lt hr7]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / 7 =
      ((m / 7 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
        ((m : ZMod 7).val : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 7) := by
    have hdivC : (m : ℂ) = 7 * ((m / 7 : ℤ) : ℂ) + ((m : ZMod 7).val : ℂ) := by
      have : (m : ℤ) = 7 * (m / 7) + ((m : ZMod 7).val : ℤ) := by omega
      exact_mod_cast this
    rw [hdivC]
    field_simp
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_nat_mul]
  rfl

/-- Elementary 9-term quadratic Gauss sum: for any primitive 9th root of unity `ζ`
    (`ζ ^ 9 = 1` and `ζ ^ 3 ≠ 1`), `∑ k : Fin 9, ζ ^ (k.val ^ 2) = 3`. -/
private lemma gauss_sum_fin9 {ζ : ℂ} (h9 : ζ ^ 9 = 1) (h3 : ζ ^ 3 ≠ 1) :
    ∑ k : Fin 9, ζ ^ (k.val ^ 2) = 3 := by
  have hcyc : 1 + ζ ^ 3 + ζ ^ 6 = 0 := by
    have hfac : (ζ ^ 3 - 1) * (1 + ζ ^ 3 + ζ ^ 6) = ζ ^ 9 - 1 := by ring
    rw [h9, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h3)
  have hred : ∀ n : ℕ, ζ ^ n = ζ ^ (n % 9) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 9]
    rw [pow_add, pow_mul, h9, one_pow, one_mul]
  have hsum : ∑ k : Fin 9, ζ ^ (k.val ^ 2) =
      ζ ^ 0 + ζ ^ 1 + ζ ^ 4 + ζ ^ 9 + ζ ^ 16 + ζ ^ 25 + ζ ^ 36 + ζ ^ 49 + ζ ^ 64 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
    ring
  rw [hsum, hred 9, hred 16, hred 25, hred 36, hred 49, hred 64]
  norm_num
  linear_combination 2 * ζ * hcyc

private lemma exp_44_pi_I_div4 :
    Complex.exp (((44 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I / 4) = -1 := by
  have harg : ((44 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I / 4 =
      ((5 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]

private lemma finrank_range_mul_le_left {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Matrix α β (ZMod 7)) (Q : Matrix β γ (ZMod 7)) :
    Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin (P * Q))) ≤
      Module.finrank (ZMod 7) (LinearMap.range (Matrix.mulVecLin P)) := by
  have hle : LinearMap.range (Matrix.mulVecLin (P * Q)) ≤ LinearMap.range (Matrix.mulVecLin P) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Q.mulVec v, by simp [Matrix.mulVec_mulVec]⟩
  exact Submodule.finrank_mono hle

private lemma finrank_range_mul_le_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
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

/-- Direct helper: `9 • x = 0` in `DiscriminantGroup G` whenever `7 ∣ x i` for all `i`. -/
private lemma nine_smul_mk_eq_of_mod7 {n : ℕ} (G B : Matrix (Fin n) (Fin n) ℤ)
    (hGB : G * B = (63 : ℤ) • 1) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ZMod 7) = (y i : ZMod 7)) :
    Submodule.Quotient.mk (p := Matrix.discSubmodule G) ((9 : ℤ) • x) =
      Submodule.Quotient.mk (p := Matrix.discSubmodule G) ((9 : ℤ) • y) := by
  rw [Submodule.Quotient.eq]
  have hdvd : ∀ i, (7 : ℤ) ∣ (x - y) i := fun i => by
    have h0 : (((x - y) i : ℤ) : ZMod 7) = 0 := by simp [Pi.sub_apply, hxy i]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((x - y) i) 7).mp h0
  choose t ht using hdvd
  have hdiff : x - y = (7 : ℤ) • t := by ext i; exact ht i
  refine ⟨B.mulVec t, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hGB, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← smul_sub, hdiff, smul_smul]
  norm_num

/-- Direct linear map `fMod : (Fin n → ZMod 7) →ₗ[ℤ] DiscriminantGroup G`, `v ↦ mk (9 • v.val)`. -/
private noncomputable def zmod7ToDisc {n : ℕ} (G B : Matrix (Fin n) (Fin n) ℤ)
    (hGB : G * B = (63 : ℤ) • 1) :
    (Fin n → ZMod 7) →ₗ[ℤ] Matrix.DiscriminantGroup G where
  toFun v := Submodule.Quotient.mk (p := Matrix.discSubmodule G) ((9 : ℤ) • fun i => ((v i).val : ℤ))
  map_add' u v := by
    rw [← Submodule.Quotient.mk_add, ← smul_add]
    exact nine_smul_mk_eq_of_mod7 G B hGB _ _ fun i => by simp
  map_smul' c v := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, smul_comm]
    exact nine_smul_mk_eq_of_mod7 G B hGB _ _ fun i => by simp

/-- Canonical injective map `j₇ : (Fin n → ZMod 7) / im(G mod 7) →ₗ[ℤ] DiscriminantGroup G`
    sending `y ↦ 9 • y (mod G ℤ^n)` whenever `G * B = 63 • 1`. -/
private noncomputable def cokerMod7ToDisc {n : ℕ} (G B : Matrix (Fin n) (Fin n) ℤ)
    (hGB : G * B = (63 : ℤ) • 1) :
    ((Fin n → ZMod 7) ⧸ LinearMap.range (Matrix.mulVecLin (G.map (Int.cast : ℤ → ZMod 7)))) →ₗ[ℤ]
      Matrix.DiscriminantGroup G :=
  Submodule.liftQ
    ((LinearMap.range (Matrix.mulVecLin (G.map (Int.cast : ℤ → ZMod 7)))).restrictScalars ℤ)
    (zmod7ToDisc G B hGB)
    (by
      rintro _ ⟨u7, rfl⟩
      rw [LinearMap.mem_ker]
      let uZ : Fin n → ℤ := fun i => (u7 i).val
      have heq := nine_smul_mk_eq_of_mod7 G B hGB
        (fun i => (((G.map (Int.cast : ℤ → ZMod 7)).mulVecLin u7) i).val)
        (G.mulVec uZ) (fun i => by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, uZ,
            Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val])
      change Submodule.Quotient.mk (p := Matrix.discSubmodule G) _ = 0
      rw [heq, Submodule.Quotient.mk_eq_zero]
      exact ⟨(9 : ℤ) • uZ, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul]⟩)

private lemma cokerMod7ToDisc_apply {n : ℕ} (G B : Matrix (Fin n) (Fin n) ℤ)
    (hGB : G * B = (63 : ℤ) • 1) (x : Fin n → ℤ) :
    cokerMod7ToDisc G B hGB
      (Submodule.Quotient.mk (p := LinearMap.range (Matrix.mulVecLin (G.map (Int.cast : ℤ → ZMod 7))))
        (fun i => (x i : ZMod 7))) =
      Submodule.Quotient.mk (p := Matrix.discSubmodule G) ((9 : ℤ) • x) := by
  change zmod7ToDisc G B hGB (fun i => (x i : ZMod 7)) = _
  exact nine_smul_mk_eq_of_mod7 G B hGB _ _ fun i => by simp

private lemma cokerMod7ToDisc_injective {n : ℕ} (G B : Matrix (Fin n) (Fin n) ℤ)
    (hGB : G * B = (63 : ℤ) • 1) :
    Function.Injective (cokerMod7ToDisc G B hGB) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using Submodule.Quotient.induction_on with | _ v =>
  let x : Fin n → ℤ := fun i => (v i).val
  have hvx : v = fun i => (x i : ZMod 7) := by ext i; simp [x]
  rw [hvx] at hq ⊢
  rw [cokerMod7ToDisc_apply] at hq
  rw [Submodule.Quotient.mk_eq_zero] at hq ⊢
  rcases hq with ⟨u, hu⟩
  refine ⟨fun i => (4 * u i : ZMod 7), ?_⟩
  ext i
  have h9x : (9 : ℤ) * x i = (G.mulVec u) i := by
    have := congrFun hu i
    simpa [Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul] using this.symm
  have hcomb : x i = 4 * (G.mulVec u) i - 35 * x i := by omega
  have hcast := congrArg (Int.cast : ℤ → ZMod 7) hcomb
  have h35 : ((35 : ℤ) : ZMod 7) = 0 := by decide
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, h35, zero_mul, sub_zero] at hcast
  rw [hcast]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

private lemma cokerMod7ToDisc_seven {n : ℕ} (G B : Matrix (Fin n) (Fin n) ℤ)
    (hGB : G * B = (63 : ℤ) • 1) (y) :
    (7 : ℤ) • cokerMod7ToDisc G B hGB y = 0 := by
  induction y using Submodule.Quotient.induction_on with | _ v =>
  let x : Fin n → ℤ := fun i => (v i).val
  have hvx : v = fun i => (x i : ZMod 7) := by ext i; simp [x]
  rw [hvx, cokerMod7ToDisc_apply, ← Submodule.Quotient.mk_smul, smul_smul]
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨B.mulVec x, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hGB, Matrix.smul_mulVec, Matrix.one_mulVec]
  norm_num

/-- Helper: rank duality `e = 44 - rankMod7 G` and `rankMod7 B = e` for `G * B = 63 • 1`, `G.det = 9 * 7 ^ e`. -/
private lemma rank_duality_44 (G B : Matrix (Fin 44) (Fin 44) ℤ) (e : ℕ) (i₀ : Fin 44)
    (hG_symm : G.IsSymm) (hB_symm : B.IsSymm)
    (hGB : G * B = (63 : ℤ) • 1) (hG_det : G.det = 9 * 7 ^ e)
    (hB_i0 : ¬ ((3 : ℤ) ∣ B i₀ i₀)) :
    let G7 := G.map (Int.cast : ℤ → ZMod 7)
    let B7 := B.map (Int.cast : ℤ → ZMod 7)
    B * G = (63 : ℤ) • 1 ∧ e ≤ 44 ∧ B.det = 9 ^ 43 * 7 ^ (44 - e) ∧
    e = 44 - rankMod7 G ∧ rankMod7 B = e ∧
    G7 * B7 = 0 ∧ B7 * G7 = 0 ∧
    LinearMap.range (Matrix.mulVecLin G7) = LinearMap.ker (Matrix.mulVecLin B7) ∧
    Function.Injective (fun k : Fin 9 =>
      (k.val : ℤ) • Submodule.Quotient.mk (p := Matrix.discSubmodule G) ((7 : ℤ) • Pi.single i₀ 1)) := by
  intro G7 B7
  have hBA : B * G = (63 : ℤ) • 1 := by
    calc B * G = Bᵀ * Gᵀ := by rw [hB_symm.eq, hG_symm.eq]
      _ = (G * B)ᵀ := (Matrix.transpose_mul G B).symm
      _ = ((63 : ℤ) • (1 : Matrix (Fin 44) (Fin 44) ℤ))ᵀ := by rw [hGB]
      _ = (63 : ℤ) • 1 := by rw [Matrix.transpose_smul, Matrix.transpose_one]
  have hG_det_ne : G.det ≠ 0 := by rw [hG_det]; positivity
  have hdet_prod : G.det * B.det = 63 ^ 44 := by
    have h1 := congrArg Matrix.det hGB
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h1
    exact h1
  have he_le44 : e ≤ 44 := by
    have h7dvd : (7 : ℤ) ^ e ∣ (7 : ℤ) ^ 44 * (9 : ℤ) ^ 44 := by
      refine ⟨9 * B.det, ?_⟩
      have h63 : (63 : ℤ) ^ 44 = (7 : ℤ) ^ 44 * (9 : ℤ) ^ 44 := by rw [← mul_pow]; norm_num
      rw [← h63, ← hdet_prod, hG_det]; ring
    have h7dvdN : 7 ^ e ∣ 7 ^ 44 * 9 ^ 44 := by simpa using Int.natAbs_dvd_natAbs.mpr h7dvd
    have h7only : 7 ^ e ∣ 7 ^ 44 :=
      (Nat.Coprime.pow e 44 (by decide : Nat.Coprime 7 9)).dvd_of_dvd_mul_right h7dvdN
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 7)).mp h7only
  have hB_det : B.det = 9 ^ 43 * 7 ^ (44 - e) := by
    have h63 : (63 : ℤ) ^ 44 = (9 * 7 ^ e) * (9 ^ 43 * 7 ^ (44 - e)) := by
      have h1 : (9 : ℤ) * 9 ^ 43 = 9 ^ 44 := by ring
      have h2 : (7 : ℤ) ^ e * 7 ^ (44 - e) = 7 ^ 44 := by
        rw [← pow_add, Nat.add_sub_of_le he_le44]
      calc (63 : ℤ) ^ 44 = (9 * 7 : ℤ) ^ 44 := by norm_num
        _ = 9 ^ 44 * 7 ^ 44 := mul_pow 9 7 44
        _ = (9 * 9 ^ 43) * (7 ^ e * 7 ^ (44 - e)) := by rw [h1, h2]
        _ = (9 * 7 ^ e) * (9 ^ 43 * 7 ^ (44 - e)) := by ring
    rw [hG_det] at hdet_prod
    exact mul_left_cancel₀ (by positivity : (9 : ℤ) * 7 ^ e ≠ 0) (hdet_prod.trans h63)
  have hB_det_ne : B.det ≠ 0 := by rw [hB_det]; positivity
  let _ : Fintype (Matrix.DiscriminantGroup G) :=
    @Fintype.ofFinite _ (Matrix.finite_discriminantGroup G hG_det_ne)
  let _ : Fintype (Matrix.DiscriminantGroup B) :=
    @Fintype.ofFinite _ (Matrix.finite_discriminantGroup B hB_det_ne)
  let g₃ : Matrix.DiscriminantGroup G :=
    Submodule.Quotient.mk (p := Matrix.discSubmodule G) ((7 : ℤ) • Pi.single i₀ 1)
  have h9g₃ : (9 : ℤ) • g₃ = 0 := by
    change Submodule.Quotient.mk (p := Matrix.discSubmodule G)
      ((9 : ℤ) • ((7 : ℤ) • Pi.single i₀ (1 : ℤ))) = 0
    rw [smul_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨B.mulVec (Pi.single i₀ 1), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hGB, Matrix.smul_mulVec, Matrix.one_mulVec]
    norm_num
  let q : Fin 9 → Matrix.DiscriminantGroup G := fun k => (k.val : ℤ) • g₃
  have h9q : ∀ k : Fin 9, (9 : ℤ) • q k = 0 := fun k => by
    dsimp only [q]; rw [smul_comm, h9g₃, smul_zero]
  have hq_inj : Function.Injective q := by
    intro a b hab
    have hdiff : ((a.val : ℤ) - (b.val : ℤ)) • g₃ = 0 := by rw [sub_smul, sub_eq_zero]; exact hab
    change Submodule.Quotient.mk (p := Matrix.discSubmodule G)
      (((a.val : ℤ) - (b.val : ℤ)) • ((7 : ℤ) • Pi.single i₀ (1 : ℤ))) = 0 at hdiff
    rw [Submodule.Quotient.mk_eq_zero] at hdiff
    rcases hdiff with ⟨u, hu⟩
    have hBu := congrArg B.mulVec hu
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hBA, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_smul] at hBu
    have hi := congrFun hBu i₀
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply] at hi
    have h9u : 9 * u i₀ = ((a.val : ℤ) - (b.val : ℤ)) * B i₀ i₀ := by linarith
    have hcop : IsCoprime (9 : ℤ) (B i₀ i₀) := by
      have h3cop : IsCoprime (3 : ℤ) (B i₀ i₀) := Int.prime_three.coprime_iff_not_dvd.mpr hB_i0
      rw [show (9 : ℤ) = 3 ^ 2 by norm_num]; exact h3cop.pow_left
    obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_right ⟨u i₀, h9u.symm⟩
    have ha := a.isLt; have hb := b.isLt
    have habZ : (a.val : ℤ) = (b.val : ℤ) := by omega
    exact Fin.ext (by omega)
  let CokerG := (Fin 44 → ZMod 7) ⧸ LinearMap.range (Matrix.mulVecLin G7)
  let CokerB := (Fin 44 → ZMod 7) ⧸ LinearMap.range (Matrix.mulVecLin B7)
  let j₇ := cokerMod7ToDisc G B hGB
  have hj₇_inj := cokerMod7ToDisc_injective G B hGB
  have h7j := cokerMod7ToDisc_seven G B hGB
  let Φ : Fin 9 × CokerG → Matrix.DiscriminantGroup G := fun p => q p.1 + j₇ p.2
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨a, y⟩ ⟨b, y'⟩ hab
    dsimp only [Φ] at hab
    have hdiff : q a - q b = j₇ (y' - y) := by
      rw [map_sub]; exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (j₇ y')]; exact hab)
    have h9d : (9 : ℤ) • (q a - q b) = 0 := by rw [smul_sub, h9q a, h9q b, sub_zero]
    have h7d : (7 : ℤ) • (q a - q b) = 0 := by rw [hdiff]; exact h7j (y' - y)
    have hd0 : q a - q b = 0 := by
      have hcomb : q a - q b = (4 : ℤ) • ((9 : ℤ) • (q a - q b)) -
          (5 : ℤ) • ((7 : ℤ) • (q a - q b)) := by
        rw [smul_smul, smul_smul]; norm_num; module
      rw [hcomb, h9d, h7d, smul_zero, smul_zero, sub_zero]
    exact Prod.ext (hq_inj (sub_eq_zero.mp hd0))
      (sub_eq_zero.mp (hj₇_inj (by rw [map_zero]; rw [hd0] at hdiff; exact hdiff.symm))).symm
  have hcard_CokerG : Fintype.card CokerG = 7 ^ (44 - rankMod7 G) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card]
    refine congrArg (7 ^ ·) ?_
    have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range (Matrix.mulVecLin G7))
    rw [Module.finrank_fin_fun] at hsum
    change Module.finrank (ZMod 7) CokerG + rankMod7 G = 44 at hsum
    omega
  have hcard_CokerB : Fintype.card CokerB = 7 ^ (44 - rankMod7 B) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card]
    refine congrArg (7 ^ ·) ?_
    have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range (Matrix.mulVecLin B7))
    rw [Module.finrank_fin_fun] at hsum
    change Module.finrank (ZMod 7) CokerB + rankMod7 B = 44 at hsum
    omega
  have hle1 : 44 - rankMod7 G ≤ e := by
    have hcard_le := Fintype.card_le_of_injective Φ hΦ_inj
    rw [Fintype.card_prod, Fintype.card_fin, hcard_CokerG,
      Matrix.card_discriminantGroup G hG_det_ne, hG_det] at hcard_le
    have hnatAbs : ((9 : ℤ) * 7 ^ e).natAbs = 9 * 7 ^ e := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    rw [hnatAbs] at hcard_le
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 7)).mp (by omega)
  have hG7_mul_B7 : G7 * B7 = 0 := by
    have h1 : (G * B).map (Int.castRingHom (ZMod 7)) = G7 * B7 := Matrix.map_mul
    rw [← h1, hGB]; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
      smul_eq_mul, Int.coe_castRingHom]
    split_ifs <;> decide
  have hB7_mul_G7 : B7 * G7 = 0 := by
    have h1 : (B * G).map (Int.castRingHom (ZMod 7)) = B7 * G7 := Matrix.map_mul
    rw [← h1, hBA]; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
      smul_eq_mul, Int.coe_castRingHom]
    split_ifs <;> decide
  have hle2 : rankMod7 B ≤ 44 - rankMod7 G := by
    have hsub : LinearMap.range (Matrix.mulVecLin B7) ≤ LinearMap.ker (Matrix.mulVecLin G7) := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        hG7_mul_B7, Matrix.zero_mulVec]
    have h1 := Submodule.finrank_mono hsub
    have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin G7)
    rw [Module.finrank_fin_fun] at h2
    change rankMod7 G + Module.finrank (ZMod 7) (LinearMap.ker (Matrix.mulVecLin G7)) = 44 at h2
    change rankMod7 B ≤ Module.finrank (ZMod 7) (LinearMap.ker (Matrix.mulVecLin G7)) at h1
    omega
  have hle3 : e ≤ rankMod7 B := by
    let j₇B : CokerB →+ Matrix.DiscriminantGroup B := (cokerMod7ToDisc B G hBA).toAddMonoidHom
    have hj₇B_inj : Function.Injective j₇B := cokerMod7ToDisc_injective B G hBA
    have hcard_range : Nat.card j₇B.range = 7 ^ (44 - rankMod7 B) := by
      let eR : CokerB ≃ j₇B.range := Equiv.ofBijective
        (fun x => ⟨j₇B x, ⟨x, rfl⟩⟩)
        ⟨fun a b h => hj₇B_inj (Subtype.ext_iff.mp h), fun ⟨_, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩⟩
      rw [← Nat.card_congr eR, Nat.card_eq_fintype_card, hcard_CokerB]
    have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup j₇B.range
    have hdvd : Nat.card j₇B.range ∣ Nat.card (Matrix.DiscriminantGroup B) :=
      ⟨Nat.card (Matrix.DiscriminantGroup B ⧸ j₇B.range), by rw [mul_comm]; exact hmul⟩
    rw [hcard_range, Matrix.natCard_discriminantGroup B hB_det_ne, hB_det] at hdvd
    have hnatAbs : ((9 : ℤ) ^ 43 * 7 ^ (44 - e)).natAbs = 9 ^ 43 * 7 ^ (44 - e) := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]; rfl
    rw [hnatAbs] at hdvd
    have h7only : 7 ^ (44 - rankMod7 B) ∣ 7 ^ (44 - e) :=
      (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 7 9)).dvd_of_dvd_mul_left hdvd
    have hsub_le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 7)).mp h7only
    have hrB_le : rankMod7 B ≤ 44 := by
      have h1 := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin B7))
      rw [Module.finrank_fin_fun] at h1; exact h1
    omega
  have he_eq : e = 44 - rankMod7 G := by omega
  have hrB_eq : rankMod7 B = e := by omega
  have hker_B7 : LinearMap.range (Matrix.mulVecLin G7) = LinearMap.ker (Matrix.mulVecLin B7) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        hB7_mul_G7, Matrix.zero_mulVec]
    · have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin B7)
      rw [Module.finrank_fin_fun] at h1
      change rankMod7 B + Module.finrank (ZMod 7) (LinearMap.ker (Matrix.mulVecLin B7)) = 44 at h1
      have hrG_le : rankMod7 G ≤ 44 := by
        have := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin G7))
        rw [Module.finrank_fin_fun] at this; exact this
      change rankMod7 G = Module.finrank (ZMod 7) (LinearMap.ker (Matrix.mulVecLin B7))
      omega
  exact ⟨hBA, he_le44, hB_det, he_eq, hrB_eq, hG7_mul_B7, hB7_mul_G7, hker_B7, hq_inj⟩

/-- **Unified Milgram Theorem for any rank-44 even positive-definite lattice `G`** with
    7/9-dual `B` (`G * B = 63 • 1`, `B` symmetric even), `G.det = 9 * 7 ^ e`, and
    `¬ (3 ∣ B i₀ i₀)`.
    Proves `e = 44 - rankMod7 G = rankMod7 B`, `Even e`, and `2 ≤ e`. -/
theorem milgram_rank44_det9_pow7 (G B : Matrix (Fin 44) (Fin 44) ℤ) (e : ℕ) (i₀ : Fin 44)
    (hG_symm : G.IsSymm) (hB_symm : B.IsSymm)
    (hG_even : ∀ i, Even (G i i)) (hB_even : ∀ i, Even (B i i))
    (hG_pos : ∀ v : Fin 44 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v)
    (hGB : G * B = (63 : ℤ) • 1)
    (hG_det : G.det = 9 * 7 ^ e)
    (hB_i0 : ¬ ((3 : ℤ) ∣ B i₀ i₀)) :
    e = 44 - rankMod7 G ∧ rankMod7 B = e ∧ Even e ∧ 2 ≤ e := by
  obtain ⟨_, _, _, he_eq, hrB_eq, hG7_mul_B7, _, hker_B7, hq_inj⟩ :=
    rank_duality_44 G B e i₀ hG_symm hB_symm hGB hG_det hB_i0
  have hG_det_ne : G.det ≠ 0 := by rw [hG_det]; positivity
  let _ : Fintype (Matrix.DiscriminantGroup G) :=
    @Fintype.ofFinite _ (Matrix.finite_discriminantGroup G hG_det_ne)
  let G7 := G.map (Int.cast : ℤ → ZMod 7)
  let B7 := B.map (Int.cast : ℤ → ZMod 7)
  let CokerG := (Fin 44 → ZMod 7) ⧸ LinearMap.range (Matrix.mulVecLin G7)
  let g₃ : Matrix.DiscriminantGroup G :=
    Submodule.Quotient.mk (p := Matrix.discSubmodule G) ((7 : ℤ) • Pi.single i₀ 1)
  let q : Fin 9 → Matrix.DiscriminantGroup G := fun k => (k.val : ℤ) • g₃
  let j₇ := cokerMod7ToDisc G B hGB
  have hj₇_inj := cokerMod7ToDisc_injective G B hGB
  have h7j := cokerMod7ToDisc_seven G B hGB
  have h9q : ∀ k : Fin 9, (9 : ℤ) • q k = 0 := fun k => by
    change Submodule.Quotient.mk (p := Matrix.discSubmodule G)
      ((9 : ℤ) • ((k.val : ℤ) • ((7 : ℤ) • Pi.single i₀ (1 : ℤ)))) = 0
    rw [smul_smul, smul_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨(k.val : ℤ) • B.mulVec (Pi.single i₀ 1), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hGB,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    congr 1; ring
  let Φ : Fin 9 × CokerG → Matrix.DiscriminantGroup G := fun p => q p.1 + j₇ p.2
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨a, y⟩ ⟨b, y'⟩ hab
    dsimp only [Φ] at hab
    have hdiff : q a - q b = j₇ (y' - y) := by
      rw [map_sub]; exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (j₇ y')]; exact hab)
    have h9d : (9 : ℤ) • (q a - q b) = 0 := by rw [smul_sub, h9q a, h9q b, sub_zero]
    have h7d : (7 : ℤ) • (q a - q b) = 0 := by rw [hdiff]; exact h7j (y' - y)
    have hd0 : q a - q b = 0 := by
      have hcomb : q a - q b = (4 : ℤ) • ((9 : ℤ) • (q a - q b)) -
          (5 : ℤ) • ((7 : ℤ) • (q a - q b)) := by
        rw [smul_smul, smul_smul]; norm_num; module
      rw [hcomb, h9d, h7d, smul_zero, smul_zero, sub_zero]
    exact Prod.ext (hq_inj (sub_eq_zero.mp hd0))
      (sub_eq_zero.mp (hj₇_inj (by rw [map_zero]; rw [hd0] at hdiff; exact hdiff.symm))).symm
  have hfinrank_CokerG : Module.finrank (ZMod 7) CokerG = e := by
    have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range (Matrix.mulVecLin G7))
    rw [Module.finrank_fin_fun] at hsum
    change Module.finrank (ZMod 7) CokerG + rankMod7 G = 44 at hsum
    omega
  have hΦ_card : Fintype.card (Fin 9 × CokerG) = Fintype.card (Matrix.DiscriminantGroup G) := by
    rw [Fintype.card_prod, Fintype.card_fin, Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card,
      hfinrank_CokerG, Matrix.card_discriminantGroup G hG_det_ne, hG_det, Int.natAbs_mul,
      Int.natAbs_pow]
    rfl
  let eΦ : Fin 9 × CokerG ≃ Matrix.DiscriminantGroup G :=
    Equiv.ofBijective Φ ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hΦ_card⟩)
  have h7adj : (7 : ℤ) • G.adjugate = (7 : ℤ) ^ e • B := by
    have h63adj : (63 : ℤ) • G.adjugate = G.det • B := by
      calc (63 : ℤ) • G.adjugate = G.adjugate * ((63 : ℤ) • 1) := by rw [Matrix.mul_smul, Matrix.mul_one]
        _ = G.adjugate * (G * B) := by rw [hGB]
        _ = (G.adjugate * G) * B := (Matrix.mul_assoc _ _ _).symm
        _ = G.det • B := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    have hij := congrFun (congrFun h63adj i) j
    simp only [Matrix.smul_apply, smul_eq_mul, hG_det] at hij ⊢
    linarith
  -- Orthogonality `discBilin G (q a) (j₇ y) = 1`.
  have horth : ∀ (a : Fin 9) (y : CokerG), Matrix.discBilin G (q a) (j₇ y) = 1 := by
    intro a y
    induction y using Submodule.Quotient.induction_on with | _ v =>
    let x : Fin 44 → ℤ := fun i => (v i).val
    have hvx : v = fun i => (x i : ZMod 7) := by ext i; simp [x]
    rw [hvx, cokerMod7ToDisc_apply]
    have hqa : q a = Submodule.Quotient.mk (p := Matrix.discSubmodule G)
        (((a.val : ℤ) * 7) • Pi.single i₀ (1 : ℤ)) := by
      dsimp only [q, g₃]
      rw [← Submodule.Quotient.mk_smul, smul_smul]
    rw [hqa]
    rw [Matrix.discBilin_mk hG_symm hG_det_ne]
    unfold Matrix.discBilinVal
    have hdot : (((a.val : ℤ) * 7) • Pi.single i₀ (1 : ℤ)) ⬝ᵥ G.adjugate.mulVec ((9 : ℤ) • x) =
        ((a.val : ℤ) * (Pi.single i₀ (1 : ℤ) ⬝ᵥ B.mulVec x)) * G.det := by
      have h1 : (((a.val : ℤ) * 7) • Pi.single i₀ (1 : ℤ)) ⬝ᵥ G.adjugate.mulVec ((9 : ℤ) • x) =
          (a.val : ℤ) * 9 * (Pi.single i₀ (1 : ℤ) ⬝ᵥ ((7 : ℤ) • G.adjugate).mulVec x) := by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
      rw [h1, h7adj, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hG_det]; ring
    rw [hdot]
    have hGC : (G.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hG_det_ne
    have harg : 2 * (Real.pi : ℂ) * Complex.I *
        ((((a.val : ℤ) * (Pi.single i₀ (1 : ℤ) ⬝ᵥ B.mulVec x)) * G.det : ℤ) : ℂ) / (G.det : ℂ) =
        (((a.val : ℤ) * (Pi.single i₀ (1 : ℤ) ⬝ᵥ B.mulVec x) : ℤ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [Int.cast_mul]; field_simp [hGC]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I _
  -- 9-part Gauss sum = 3.
  obtain ⟨m₀, hm₀⟩ := hB_even i₀
  have hB_i0_2m : B i₀ i₀ = 2 * m₀ := by omega
  have h3ndvd_m₀ : ¬ ((3 : ℤ) ∣ m₀) := fun ⟨t, ht⟩ => hB_i0 ⟨2 * t, by omega⟩
  let ζ₉ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((7 * m₀ : ℤ) : ℂ) / 9)
  have hζ₉_9 : ζ₉ ^ 9 = 1 := by
    dsimp only [ζ₉]
    rw [← Complex.exp_nat_mul]
    have harg : (9 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * ((7 * m₀ : ℤ) : ℂ) / 9) =
        ((7 * m₀ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; field_simp
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I _
  have hζ₉_3 : ζ₉ ^ 3 ≠ 1 := by
    intro h1
    dsimp only [ζ₉] at h1
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmul : ((7 * m₀ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        ((3 * n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have harg : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * ((7 * m₀ : ℤ) : ℂ) / 9) =
          ((7 * m₀ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) / 3 := by push_cast; ring
      rw [harg] at hn
      have h3 := congrArg (· * 3) hn
      push_cast at h3 ⊢; linear_combination h3
    have hZ : (7 * m₀ : ℤ) = 3 * n := by exact_mod_cast mul_right_cancel₀ hpi hmul
    exact h3ndvd_m₀ ⟨n - 2 * m₀, by omega⟩
  have hsum9 : ∑ a : Fin 9, Matrix.discChar G (q a) = 3 := by
    have hchar_qa : ∀ a : Fin 9, Matrix.discChar G (q a) = ζ₉ ^ (a.val ^ 2) := fun a => by
      have hqa : q a = Submodule.Quotient.mk (p := Matrix.discSubmodule G)
          (((a.val : ℤ) * 7) • Pi.single i₀ (1 : ℤ)) := by
        dsimp only [q, g₃]
        rw [← Submodule.Quotient.mk_smul, smul_smul]
      rw [hqa]
      rw [Matrix.discChar_mk hG_symm hG_even hG_det_ne]
      unfold Matrix.discQuadVal
      have hq9 : (((a.val : ℤ) * 7) • Pi.single i₀ (1 : ℤ)) ⬝ᵥ
          G.adjugate.mulVec (((a.val : ℤ) * 7) • Pi.single i₀ (1 : ℤ)) =
          (a.val : ℤ) ^ 2 * 7 * (7 : ℤ) ^ e * B i₀ i₀ := by
        have h1 : (((a.val : ℤ) * 7) • Pi.single i₀ (1 : ℤ)) ⬝ᵥ
            G.adjugate.mulVec (((a.val : ℤ) * 7) • Pi.single i₀ (1 : ℤ)) =
            (a.val : ℤ) ^ 2 * 7 *
              (Pi.single i₀ (1 : ℤ) ⬝ᵥ ((7 : ℤ) • G.adjugate).mulVec (Pi.single i₀ 1)) := by
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, Matrix.smul_mulVec,
            dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
        rw [h1, h7adj, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          Matrix.mulVec_single, single_dotProduct]
        simp [mul_assoc, mul_left_comm, mul_comm]
      rw [hq9, hB_i0_2m, hG_det]
      dsimp only [ζ₉]
      rw [← Complex.exp_nat_mul]
      refine congrArg Complex.exp ?_
      have h7eC : ((7 : ℂ) ^ e) ≠ 0 := pow_ne_zero e (by norm_num)
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Nat.cast_pow]
      field_simp [h7eC]
    simp_rw [hchar_qa]
    exact gauss_sum_fin9 hζ₉_9 hζ₉_3
  -- 7-part sum over `CokerG` via `quad_gauss7`.
  have hchar_j7 : ∀ x : Fin 44 → ℤ,
      Matrix.discChar G (j₇ (Submodule.Quotient.mk (fun i => (x i : ZMod 7)))) =
        ConwayLattice.R13Oddity.e7 zeta7
          ((fun i => (x i : ZMod 7)) ⬝ᵥ B7.mulVec (fun i => (x i : ZMod 7))) := by
    intro x
    rw [cokerMod7ToDisc_apply, Matrix.discChar_mk hG_symm hG_even hG_det_ne]
    unfold Matrix.discQuadVal
    have hq7 : 7 * (((9 : ℤ) • x) ⬝ᵥ G.adjugate.mulVec ((9 : ℤ) • x)) =
        9 * G.det * (x ⬝ᵥ B.mulVec x) := by
      have h1 : 7 * (((9 : ℤ) • x) ⬝ᵥ G.adjugate.mulVec ((9 : ℤ) • x)) =
          81 * (x ⬝ᵥ ((7 : ℤ) • G.adjugate).mulVec x) := by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
      rw [h1, h7adj, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hG_det]; ring
    obtain ⟨t, ht⟩ := Matrix.quad_even_of_symm_diag_even B hB_symm hB_even x
    have hquad2t : x ⬝ᵥ B.mulVec x = 2 * t := by omega
    have hGC : (G.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hG_det_ne
    have hq7C : (7 : ℂ) * ((((9 : ℤ) • x) ⬝ᵥ G.adjugate.mulVec ((9 : ℤ) • x) : ℤ) : ℂ) =
        9 * (G.det : ℂ) * ((2 * t : ℤ) : ℂ) := by
      rw [← hquad2t]; exact_mod_cast hq7
    have harg : (Real.pi : ℂ) * Complex.I *
        ((((9 : ℤ) • x) ⬝ᵥ G.adjugate.mulVec ((9 : ℤ) • x) : ℤ) : ℂ) / (G.det : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((9 * t : ℤ) : ℂ) / 7 := by
      have h7ne : (7 : ℂ) ≠ 0 := by norm_num
      rw [div_eq_div_iff hGC h7ne]
      push_cast at hq7C ⊢
      linear_combination (Real.pi : ℂ) * Complex.I * hq7C
    rw [harg, exp_two_pi_I_div7_eq_e7]
    refine congrArg (ConwayLattice.R13Oddity.e7 zeta7) ?_
    have h9eq2 : ((9 * t : ℤ) : ZMod 7) = ((2 * t : ℤ) : ZMod 7) := by
      rw [Int.cast_mul, Int.cast_mul, show ((9 : ℤ) : ZMod 7) = 2 by decide,
        show ((2 : ℤ) : ZMod 7) = 2 by decide]
    rw [h9eq2, ← hquad2t]
    simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul, B7, Matrix.map_apply]
  let bV : Module.Basis (Fin e) (ZMod 7) CokerG :=
    (Module.finBasis (ZMod 7) CokerG).reindex (finCongr hfinrank_CokerG)
  let u : Fin e → (Fin 44 → ZMod 7) := fun i => Quotient.out (bV i)
  let Q7 : Matrix (Fin e) (Fin e) (ZMod 7) := Matrix.of fun i j => u i ⬝ᵥ B7.mulVec (u j)
  have hB7_sym : B7.IsSymm := by
    dsimp only [B7]; rw [Matrix.IsSymm, ← Matrix.transpose_map, hB_symm.eq]
  have hQ7_symm : Q7.IsSymm := by
    ext i j
    simp only [Q7, Matrix.transpose_apply, Matrix.of_apply]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hB7_sym.eq]
  have hQ7_det : Q7.det ≠ 0 := by
    by_cases he0 : e = 0
    · have : IsEmpty (Fin e) := by rw [he0]; infer_instance
      rw [Matrix.det_isEmpty]; exact one_ne_zero
    intro hdet0
    obtain ⟨c, hc_ne, hQc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let v : Fin 44 → ZMod 7 := ∑ j : Fin e, c j • u j
    have hv_orth : ∀ i : Fin e, u i ⬝ᵥ B7.mulVec v = 0 := fun i => by
      have hi : (Q7.mulVec c) i = 0 := congrFun hQc i
      have hcalc : u i ⬝ᵥ B7.mulVec v = (Q7.mulVec c) i := by
        dsimp only [v]
        rw [Matrix.mulVec_sum, dotProduct_sum]
        change ∑ j : Fin e, u i ⬝ᵥ B7.mulVec (c j • u j) = ∑ j : Fin e, Q7 i j * c j
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
        rfl
      rw [hcalc, hi]
    have hv_orth_all : ∀ w : Fin 44 → ZMod 7, w ⬝ᵥ B7.mulVec v = 0 := fun w => by
      let qw : CokerG := Submodule.Quotient.mk w
      let cw := bV.equivFun qw
      have hw_diff : w - ∑ i : Fin e, cw i • u i ∈ LinearMap.range (Matrix.mulVecLin G7) := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change (LinearMap.range (Matrix.mulVecLin G7)).mkQ (w - ∑ i : Fin e, cw i • u i) = 0
        rw [map_sub, map_sum]
        have hsum_mk : ∑ i : Fin e,
            (LinearMap.range (Matrix.mulVecLin G7)).mkQ (cw i • u i) = qw := by
          have hterm : ∀ i : Fin e,
              (LinearMap.range (Matrix.mulVecLin G7)).mkQ (cw i • u i) = cw i • bV i := fun i => by
            rw [map_smul]; exact congrArg (cw i • ·) (Quotient.out_eq (bV i))
          simp_rw [hterm]; exact bV.sum_repr qw
        rw [hsum_mk]; exact sub_self qw
      rcases hw_diff with ⟨z, hz⟩
      have hw_eq : w = G7.mulVec z + ∑ i : Fin e, cw i • u i := by
        have hz' : G7.mulVec z = w - ∑ i : Fin e, cw i • u i := hz
        rw [hz']; abel
      rw [hw_eq, add_dotProduct, sum_dotProduct]
      have hG7v : G7.mulVec z ⬝ᵥ B7.mulVec v = 0 := by
        have hG7_sym : G7.IsSymm := by
          dsimp only [G7]; rw [Matrix.IsSymm, ← Matrix.transpose_map, hG_symm.eq]
        calc G7.mulVec z ⬝ᵥ B7.mulVec v
            = (z ᵥ* G7ᵀ) ⬝ᵥ B7.mulVec v := by rw [Matrix.vecMul_transpose]
          _ = z ⬝ᵥ (G7 * B7).mulVec v := by
              rw [hG7_sym.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = 0 := by rw [hG7_mul_B7, Matrix.zero_mulVec, dotProduct_zero]
      rw [hG7v, zero_add]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_dotProduct, hv_orth i, smul_zero]
    have hB7v : B7.mulVec v = 0 := by
      ext k; simpa [single_dotProduct] using hv_orth_all (Pi.single k 1)
    have hmk0 : Submodule.Quotient.mk (p := LinearMap.range (Matrix.mulVecLin G7)) v = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (by rw [hker_B7]; exact hB7v)
    have hlin : ∑ j : Fin e, c j • bV j = 0 := by
      have h1 : (LinearMap.range (Matrix.mulVecLin G7)).mkQ v = 0 := hmk0
      simp only [v, map_sum, map_smul] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => congrArg (c j • ·) (Quotient.out_eq (bV j)).symm
    exact hc_ne (funext fun j => Fintype.linearIndependent_iff.mp bV.linearIndependent c hlin j)
  have hsum7 : ∑ y : CokerG, Matrix.discChar G (j₇ y) =
      (ConwayLattice.R13Oddity.chi7 Q7.det : ℂ) * ConwayLattice.R13Oddity.gauss7 zeta7 ^ e := by
    let eK : (Fin e → ZMod 7) ≃ CokerG := bV.equivFun.symm.toEquiv
    rw [← Fintype.sum_equiv eK _ _ (fun _ => rfl)]
    let uInt : Fin e → (Fin 44 → ℤ) := fun i j => (u i j).val
    have hrew : ∀ c : Fin e → ZMod 7,
        Matrix.discChar G (j₇ (eK c)) = ConwayLattice.R13Oddity.e7 zeta7 (c ⬝ᵥ Q7.mulVec c) := by
      intro c
      have heKc : eK c = Submodule.Quotient.mk
          (fun j => ((∑ i : Fin e, ((c i).val : ℤ) • uInt i) j : ZMod 7)) := by
        change bV.equivFun.symm c = _
        rw [Module.Basis.equivFun_symm_apply]
        have hmk : ∑ i : Fin e, c i • bV i =
            Submodule.Quotient.mk (p := LinearMap.range (Matrix.mulVecLin G7))
              (∑ i : Fin e, c i • u i) := by
          change _ = (LinearMap.range (Matrix.mulVecLin G7)).mkQ (∑ i : Fin e, c i • u i)
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]; exact congrArg (c i • ·) (Quotient.out_eq (bV i)).symm
        rw [hmk]
        refine congrArg (Submodule.Quotient.mk (p := LinearMap.range (Matrix.mulVecLin G7))) ?_
        ext j
        simp only [uInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
          Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [heKc, hchar_j7]
      refine congrArg (ConwayLattice.R13Oddity.e7 zeta7) ?_
      have hvec : (fun j => ((∑ i : Fin e, ((c i).val : ℤ) • uInt i) j : ZMod 7)) =
          ∑ i : Fin e, c i • u i := by
        ext j
        simp only [uInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
          Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hvec]
      calc (∑ i : Fin e, c i • u i) ⬝ᵥ B7.mulVec (∑ j : Fin e, c j • u j)
          = ∑ i : Fin e, c i * (u i ⬝ᵥ ∑ j : Fin e, c j • B7.mulVec (u j)) := by
            simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, smul_dotProduct,
              smul_eq_mul]
        _ = ∑ i : Fin e, c i * ∑ j : Fin e, Q7 i j * c j := by
            refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
            simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, Q7, Matrix.of_apply]
            refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        _ = c ⬝ᵥ Q7.mulVec c := rfl
    simp_rw [hrew]
    exact ConwayLattice.R13QuadSumF7.quad_gauss7 root7_zeta7 Q7 hQ7_symm hQ7_det
  -- Apply `Matrix.milgram_even_posdef G`!
  have hsum_factor : ∑ x : Matrix.DiscriminantGroup G, Matrix.discChar G x =
      3 * ((ConwayLattice.R13Oddity.chi7 Q7.det : ℂ) * ConwayLattice.R13Oddity.gauss7 zeta7 ^ e) := by
    rw [← Fintype.sum_equiv eΦ _ _ (fun _ => rfl)]
    simp only [eΦ, Equiv.ofBijective_apply, Φ]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (a : Fin 9) (y : CokerG),
        Matrix.discChar G (q a + j₇ y) = Matrix.discChar G (q a) * Matrix.discChar G (j₇ y) :=
      fun a y => by rw [Matrix.discChar_add hG_symm hG_even hG_det_ne, horth a y, mul_one]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hsum9, hsum7]
  have hMilgram := Matrix.milgram_even_posdef G hG_symm hG_even hG_pos
  rw [finsum_eq_sum_of_fintype, hsum_factor, hG_det, exp_44_pi_I_div4] at hMilgram
  have hsqrt_rhs : (Real.sqrt (((9 : ℤ) * (7 : ℤ) ^ e : ℤ) : ℝ) : ℂ) =
      3 * (Real.sqrt 7 : ℂ) ^ e := by
    have hsqrt_pow7 : Real.sqrt ((7 : ℝ) ^ e) = (Real.sqrt 7) ^ e := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
      show Real.sqrt (9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      hsqrt_pow7]
    push_cast; rfl
  rw [hsqrt_rhs] at hMilgram
  have hmain : (ConwayLattice.R13Oddity.chi7 Q7.det : ℂ) *
      ConwayLattice.R13Oddity.gauss7 zeta7 ^ e = -((Real.sqrt 7 : ℂ) ^ e) := by
    apply mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0); linear_combination hMilgram
  have hg_sq : (ConwayLattice.R13Oddity.gauss7 zeta7) ^ 2 = -7 :=
    ConwayLattice.R13Oddity.gauss7_sq root7_zeta7
  have hs_sq : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]; norm_num
  have hchi_sq : (ConwayLattice.R13Oddity.chi7 Q7.det : ℂ) ^ 2 = 1 := by
    unfold ConwayLattice.R13Oddity.chi7; rw [if_neg hQ7_det]; split_ifs <;> norm_num
  have hsq_eq := congrArg (· ^ 2) hmain
  rw [mul_pow, hchi_sq, one_mul, neg_sq, ← pow_mul, mul_comm e 2, pow_mul, hg_sq,
    ← pow_mul, mul_comm e 2, pow_mul, hs_sq] at hsq_eq
  have he_even : Even e := by
    rcases Nat.even_or_odd e with hev | ⟨k, hk⟩
    · exact hev
    · exfalso
      rw [hk, neg_pow, Odd.neg_one_pow ⟨k, rfl⟩] at hsq_eq
      have h7ne : (7 : ℂ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h0 : (2 : ℂ) * (7 : ℂ) ^ (2 * k + 1) = 0 := by linear_combination -hsq_eq
      exact mul_ne_zero (by norm_num) h7ne h0
  have he_ne0 : e ≠ 0 := by
    intro he0; subst he0
    have : IsEmpty (Fin 0) := inferInstance
    have hdet1 : Q7.det = 1 := Matrix.det_isEmpty
    rw [hdet1, ConwayLattice.R13Oddity.chi7_one, pow_zero, pow_zero] at hmain
    norm_num at hmain
  have he_ge2 : 2 ≤ e := by obtain ⟨m, hm⟩ := he_even; omega
  exact ⟨he_eq, hrB_eq, he_even, he_ge2⟩

end UnifiedMilgram44

/-! ## Section 3. Rank-44 Saturated Eigenlattice `G_L`, Dual Even Lattice `G_N`, and Double-Sided Milgram -/

section GlobalLattices

/-- Saturated rank-44 eigenlattice package for any `Matrix99.ConwayAdj A` (zero symmetry assumptions). -/
structure Full99LatticeSystem (A : Matrix99 Nat) where
  U : Matrix (Fin 99) (Fin 44) ℤ
  V : Matrix (Fin 44) (Fin 99) ℤ
  G_L : Matrix (Fin 44) (Fin 44) ℤ
  W : Matrix (Fin 44) (Fin 44) ℤ
  b : ℕ
  i₀ : Fin 44
  hVU : V * U = 1
  hMU : M63 A * U = (63 : ℤ) • U
  hM_eq : M63 A = U * W * Uᵀ
  hG_L_eq : G_L = Uᵀ * U
  hW_eq : W = V * M63 A * Vᵀ
  hG_L_symm : G_L.IsSymm
  hW_symm : W.IsSymm
  hG_L_even : ∀ i, Even (G_L i i)
  hW_even : ∀ i, Even (W i i)
  hG_L_pos : ∀ v : Fin 44 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G_L.mulVec v
  hW_pos : ∀ v : Fin 44 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ W.mulVec v
  hWG_L : W * G_L = (63 : ℤ) • 1
  hG_LW : G_L * W = (63 : ℤ) • 1
  hb_le : b ≤ 44
  hG_L_det : G_L.det = 9 * 7 ^ b
  hW_det : W.det = 9 ^ 43 * 7 ^ (44 - b)
  hb_eq : b = rankMod7 (M63 A)
  hc_i0 : ¬ ((3 : ℤ) ∣ (V.mulVec (fun _ => 1)) i₀)
  hW_i0 : ¬ ((3 : ℤ) ∣ W i₀ i₀)

private lemma quad_AZ_even {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) (z : Fin 99 → ℤ) :
    Even (z ⬝ᵥ (AZ A).mulVec z) :=
  Matrix.quad_even_of_symm_diag_even (AZ A) (AZ_isSymm hA)
    (fun i => by rw [AZ_diag_zero hA i]; exact ⟨0, rfl⟩) z

private lemma rcard_mod9_mul_leftInv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (L : Matrix β α ℤ) (P : Matrix α β ℤ) (X : Matrix β γ ℤ) (h : L * P = 1) :
    Nat.card (LinearMap.range ((P * X).map (Int.castRingHom (ZMod 9))).mulVecLin) =
      Nat.card (LinearMap.range (X.map (Int.castRingHom (ZMod 9))).mulVecLin) := by
  let f : ℤ →+* ZMod 9 := Int.castRingHom (ZMod 9)
  have hinj : Function.Injective (P.map f).mulVecLin := by
    refine Function.LeftInverse.injective (g := (L.map f).mulVec) fun v => ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    have h1 : L.map f * P.map f = 1 := by
      rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [h1, Matrix.one_mulVec]
  have hr : LinearMap.range ((P * X).map f).mulVecLin =
      (LinearMap.range (X.map f).mulVecLin).map (P.map f).mulVecLin := by
    rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul, ← Matrix.map_mul]
  rw [hr]
  exact (Nat.card_congr (Submodule.equivMapOfInjective _ hinj _).toEquiv).symm

private lemma rcard_mod9_mul_rightInv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (X : Matrix α β ℤ) (P : Matrix β γ ℤ) (R : Matrix γ β ℤ) (h : P * R = 1) :
    Nat.card (LinearMap.range ((X * P).map (Int.castRingHom (ZMod 9))).mulVecLin) =
      Nat.card (LinearMap.range (X.map (Int.castRingHom (ZMod 9))).mulVecLin) := by
  let f : ℤ →+* ZMod 9 := Int.castRingHom (ZMod 9)
  have hr : LinearMap.range ((X * P).map f).mulVecLin =
      LinearMap.range (X.map f).mulVecLin := by
    apply le_antisymm
    · rw [Matrix.map_mul, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · have hX : X.map f = (X * P).map f * R.map f := by
        rw [← Matrix.map_mul, Matrix.mul_assoc, h, Matrix.mul_one]
      conv_lhs => rw [hX, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
  rw [hr]

private lemma card_coker_mod9_dvd_det {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) (hX : X.det ≠ 0) :
    Nat.card ((Fin n → ZMod 9) ⧸ LinearMap.range (X.map (Int.castRingHom (ZMod 9))).mulVecLin) ∣
      X.det.natAbs := by
  let f : ℤ →+* ZMod 9 := Int.castRingHom (ZMod 9)
  let K := LinearMap.range (X.map f).mulVecLin
  let red : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ZMod 9) :=
    { toFun := fun v i => (v i : ZMod 9)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  let φ : (Fin n → ℤ) →ₗ[ℤ] ((Fin n → ZMod 9) ⧸ K) := (K.mkQ.restrictScalars ℤ).comp red
  have hle : Matrix.discSubmodule X ≤ LinearMap.ker φ := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (p := K) (red (X.mulVec u)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨red u, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, red,
      LinearMap.coe_mk, AddHom.coe_mk, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul, f]
  have hsurj : Function.Surjective φ := by
    intro q
    induction q using Submodule.Quotient.induction_on with | _ v =>
    refine ⟨fun i => (v i).val, ?_⟩
    change Submodule.Quotient.mk (p := K) (fun i => ((v i).val : ZMod 9)) = Submodule.Quotient.mk v
    congr 1; ext i; simp
  let ψ : Matrix.DiscriminantGroup X →ₗ[ℤ] ((Fin n → ZMod 9) ⧸ K) :=
    Submodule.liftQ (Matrix.discSubmodule X) φ hle
  have hψ_surj : Function.Surjective ψ := fun q => by
    obtain ⟨x, hx⟩ := hsurj q
    exact ⟨Submodule.Quotient.mk x, hx⟩
  have hquot : Nat.card ((Fin n → ZMod 9) ⧸ K) ∣ Nat.card (Matrix.DiscriminantGroup X) := by
    have heq := Nat.card_congr (LinearMap.quotKerEquivOfSurjective ψ hψ_surj).toEquiv
    rw [← heq]
    have hmul' := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker ψ).toAddSubgroup
    exact ⟨Nat.card (LinearMap.ker ψ), by
      have hcard_q : Nat.card (Matrix.DiscriminantGroup X ⧸ LinearMap.ker ψ) =
          Nat.card (Matrix.DiscriminantGroup X ⧸ (LinearMap.ker ψ).toAddSubgroup) := rfl
      rw [hcard_q, hmul']; rfl⟩
  rwa [Matrix.natCard_discriminantGroup X hX] at hquot

private lemma rcard_J99_mod9 :
    Nat.card (LinearMap.range (J99.map (Int.castRingHom (ZMod 9))).mulVecLin) = 9 := by
  let f9 : ℤ →+* ZMod 9 := Int.castRingHom (ZMod 9)
  let e9 : ZMod 9 ≃ LinearMap.range (J99.map f9).mulVecLin :=
    { toFun := fun t => ⟨fun _ => t, ⟨Pi.single 0 t, by
        ext i; simp [Matrix.mulVec, dotProduct, J99, f9]⟩⟩
      invFun := fun y => y.1 0
      left_inv := fun _ => rfl
      right_inv := fun y => by
        rcases y with ⟨y, ⟨v, hv⟩⟩
        apply Subtype.ext
        ext i
        have h0 := congrFun hv 0
        have hi := congrFun hv i
        change y 0 = y i
        rw [← h0, ← hi]
        simp [Matrix.mulVec, dotProduct, J99, f9] }
  rw [← Nat.card_congr e9, Nat.card_zmod]

/-- Helper: build `Full99LatticeSystem A` from abstract factors `U, V, G_L, W` (avoids `whnf` blowup). -/
private theorem mkSystem_of_factors {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A)
    (U : Matrix (Fin 99) (Fin 44) ℤ) (V : Matrix (Fin 44) (Fin 99) ℤ)
    (G_L W : Matrix (Fin 44) (Fin 44) ℤ)
    (hVU : V * U = 1) (hMU : M63 A * U = (63 : ℤ) • U)
    (hM_eq : M63 A = U * W * Uᵀ) (hG_L_eq : G_L = Uᵀ * U) (hW_eq : W = V * M63 A * Vᵀ)
    (hWG_L : W * G_L = (63 : ℤ) • 1) : Nonempty (Full99LatticeSystem A) := by
  have hMsym : (M63 A)ᵀ = M63 A := (M63_isSymm hA).eq
  have hG_L_symm : G_L.IsSymm := by rw [Matrix.IsSymm, hG_L_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hW_symm : W.IsSymm := by
    rw [Matrix.IsSymm, hW_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hMsym, Matrix.mul_assoc]
  have hG_LW : G_L * W = (63 : ℤ) • 1 := by
    calc G_L * W = G_Lᵀ * Wᵀ := by rw [hG_L_symm.eq, hW_symm.eq]
      _ = (W * G_L)ᵀ := (Matrix.transpose_mul W G_L).symm
      _ = ((63 : ℤ) • (1 : Matrix (Fin 44) (Fin 44) ℤ))ᵀ := by rw [hWG_L]
      _ = (63 : ℤ) • 1 := by rw [Matrix.transpose_smul, Matrix.transpose_one]
  have hG_L_pos : ∀ v : Fin 44 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G_L.mulVec v := by
    intro v hv
    have hUv_ne : U *ᵥ v ≠ 0 := fun h0 => hv (by
      have h1 := congrArg V.mulVec h0
      rw [mulVec_mulVec, hVU, one_mulVec, mulVec_zero] at h1; exact h1)
    have hquad : v ⬝ᵥ G_L.mulVec v = ∑ i : Fin 99, (U *ᵥ v) i * (U *ᵥ v) i := by
      rw [hG_L_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
    rw [hquad]
    have ⟨i, hi⟩ : ∃ i, (U *ᵥ v) i ≠ 0 := by
      by_contra hall; push Not at hall; exact hUv_ne (funext hall)
    exact Finset.sum_pos' (fun k _ => mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hU_col_sum : ∀ j : Fin 44, ∑ i : Fin 99, U i j = 0 := by
    intro j
    have hJU : J99 * U = 0 := by
      have h63 : (63 : ℤ) • (J99 * U) = 0 := by
        calc (63 : ℤ) • (J99 * U) = J99 * ((63 : ℤ) • U) := by rw [Matrix.mul_smul]
          _ = J99 * (M63 A * U) := by rw [hMU]
          _ = (J99 * M63 A) * U := (Matrix.mul_assoc _ _ _).symm
          _ = 0 := by rw [J99_mul_M63 hA, Matrix.zero_mul]
      ext a b
      have h := congrFun (congrFun h63 a) b
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left (by decide)
    simpa [Matrix.mul_apply, J99] using congrFun (congrFun hJU 0) j
  have hG_L_even : ∀ j : Fin 44, Even (G_L j j) := by
    intro j
    have hdiag : G_L j j = ∑ i : Fin 99, U i j * U i j := by simp [hG_L_eq, Matrix.mul_apply]
    rw [hdiag, Int.even_iff]
    have hmod : ((∑ i : Fin 99, U i j * U i j : ℤ) : ZMod 2) =
        ((∑ i : Fin 99, U i j : ℤ) : ZMod 2) := by
      simp only [Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ∀ x : ZMod 2, x * x = x := by decide
      exact h2 _
    have hsub : ((∑ i : Fin 99, U i j * U i j - ∑ i : Fin 99, U i j : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, hmod, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hsub
    have hsum0 := hU_col_sum j
    omega
  have hW_pos : ∀ v : Fin 44 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ W.mulVec v := by
    intro v hv
    have hWv_ne : W *ᵥ v ≠ 0 := fun h0 => hv (by
      have h1 := congrArg G_L.mulVec h0
      rw [mulVec_mulVec, hG_LW, smul_mulVec, one_mulVec, mulVec_zero] at h1
      ext i
      have hi := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (by decide))
    have h63 : 63 * (v ⬝ᵥ W.mulVec v) = (W *ᵥ v) ⬝ᵥ G_L.mulVec (W *ᵥ v) := by
      calc 63 * (v ⬝ᵥ W.mulVec v)
          = v ⬝ᵥ ((63 : ℤ) • W).mulVec v := by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        _ = v ⬝ᵥ (Wᵀ * (G_L * W)).mulVec v := by
            rw [hG_LW, Matrix.mul_smul, Matrix.mul_one, hW_symm.eq]
        _ = (W *ᵥ v) ⬝ᵥ (G_L * W).mulVec v := by
            rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        _ = (W *ᵥ v) ⬝ᵥ G_L.mulVec (W *ᵥ v) := by rw [mulVec_mulVec]
    have hpos := hG_L_pos (W *ᵥ v) hWv_ne
    omega
  let c : Fin 44 → ℤ := V.mulVec (fun _ => 1)
  have hW_even : ∀ j : Fin 44, Even (W j j) := by
    intro j
    let y : Fin 44 → ℤ := Pi.single j 1
    let z : Fin 99 → ℤ := Vᵀ.mulVec y
    have hdiag : W j j = z ⬝ᵥ (M63 A).mulVec z := by
      have h1 : W j j = y ⬝ᵥ W.mulVec y := by simp [y, Matrix.mulVec_single]
      rw [h1, hW_eq, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_mulVec]
      have hvy : y ᵥ* V = z := by ext a; simp [z, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hvy]
    have hcz : ∑ i : Fin 99, z i = c ⬝ᵥ y := by
      have : (fun _ : Fin 99 => (1 : ℤ)) ⬝ᵥ Vᵀ.mulVec y = (V.mulVec (fun _ => 1)) ⬝ᵥ y := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      simpa [z, c, dotProduct] using this
    have hMz : (M63 A).mulVec z = (27 : ℤ) • z - (9 : ℤ) • (AZ A).mulVec z + J99.mulVec z := by
      simp only [M63, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hJz : z ⬝ᵥ J99.mulVec z = (∑ i : Fin 99, z i) ^ 2 := by
      have hJvec : J99.mulVec z = fun _ => ∑ k : Fin 99, z k := by
        ext i; simp [J99, Matrix.mulVec, dotProduct]
      rw [hJvec, dotProduct, ← Finset.sum_mul, sq]
    rw [hdiag, hMz, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, hJz, hcz]
    simp only [smul_eq_mul]
    obtain ⟨k, hk⟩ := quad_AZ_even hA z
    have hzz_mod2 : ((z ⬝ᵥ z : ℤ) : ZMod 2) = ((c ⬝ᵥ y : ℤ) : ZMod 2) := by
      rw [← hcz]
      simp only [dotProduct, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ∀ x : ZMod 2, x * x = x := by decide
      exact h2 _
    rw [Int.even_iff]
    have hmod2 : ((27 * (z ⬝ᵥ z) - 9 * (z ⬝ᵥ (AZ A).mulVec z) + (c ⬝ᵥ y) ^ 2 : ℤ) : ZMod 2) = 0 := by
      rw [hk]; push_cast; rw [hzz_mod2]
      have h2 : ∀ a b : ZMod 2, 27 * a - 9 * (b + b) + a ^ 2 = 0 := by decide
      exact h2 _ _
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hmod2
    omega
  -- Exact 3-part of `G_L.det` and `W.det` via `rcard_mod9`!
  have hG_L_det_pos : 0 < G_L.det := Matrix.det_pos_of_symm_pos G_L hG_L_symm hG_L_pos
  have hW_det_pos : 0 < W.det := Matrix.det_pos_of_symm_pos W hW_symm hW_pos
  have hdet_prod : G_L.det * W.det = 63 ^ 44 := by
    have h1 := congrArg Matrix.det hG_LW
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h1
    exact h1
  let f9 : ℤ →+* ZMod 9 := Int.castRingHom (ZMod 9)
  have hM_mod9 : (M63 A).map f9 = J99.map f9 := by
    ext i j
    simp only [M63, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, J99, Matrix.of_apply, smul_eq_mul, f9, Int.coe_castRingHom,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    have h27 : (27 : ZMod 9) = 0 := by decide
    have h9 : (9 : ZMod 9) = 0 := by decide
    rw [h27, h9]; simp
  have hrcard_W : Nat.card (LinearMap.range (W.map f9).mulVecLin) = 9 := by
    have hUtVt : Uᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
    have h1 : Nat.card (LinearMap.range ((M63 A).map f9).mulVecLin) =
        Nat.card (LinearMap.range (W.map f9).mulVecLin) := by
      rw [hM_eq, Matrix.mul_assoc]
      rw [rcard_mod9_mul_leftInv V U (W * Uᵀ) hVU]
      exact rcard_mod9_mul_rightInv W Uᵀ Vᵀ hUtVt
    rw [← h1, hM_mod9]
    exact rcard_J99_mod9
  have h9_43_dvd_W : 9 ^ 43 ∣ W.det.natAbs := by
    have hdiv := card_coker_mod9_dvd_det W hW_det_pos.ne'
    have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (LinearMap.range (W.map f9).mulVecLin).toAddSubgroup
    have htot : Nat.card (Fin 44 → ZMod 9) = 9 ^ 44 := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    have hq_eq : Nat.card ((Fin 44 → ZMod 9) ⧸ LinearMap.range (W.map f9).mulVecLin) = 9 ^ 43 := by
      have hcard_q : Nat.card ((Fin 44 → ZMod 9) ⧸ LinearMap.range (W.map f9).mulVecLin) * 9 =
          9 ^ 44 := by
        have h1 : Nat.card ((Fin 44 → ZMod 9) ⧸ (LinearMap.range (W.map f9).mulVecLin).toAddSubgroup) *
            Nat.card (LinearMap.range (W.map f9).mulVecLin) = Nat.card (Fin 44 → ZMod 9) := hmul.symm
        rw [hrcard_W, htot] at h1; exact h1
      have h44 : 9 ^ 44 = 9 ^ 43 * 9 := by ring
      rw [h44] at hcard_q
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 9) hcard_q
    rwa [hq_eq] at hdiv
  have h9_dvd_GL : 9 ∣ G_L.det.natAbs := by
    have hdiv := card_coker_mod9_dvd_det G_L hG_L_det_pos.ne'
    have hWG9 : W.map f9 * G_L.map f9 = 0 := by
      rw [← Matrix.map_mul, hWG_L]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
        smul_eq_mul, f9, Int.coe_castRingHom]
      split_ifs <;> decide
    have hsub : LinearMap.range (G_L.map f9).mulVecLin ≤ LinearMap.ker (W.map f9).mulVecLin := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        hWG9, Matrix.zero_mulVec]
    have htot : Nat.card (Fin 44 → ZMod 9) = 9 ^ 44 := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    have hcard_ker : Nat.card (LinearMap.ker (W.map f9).mulVecLin) = 9 ^ 43 := by
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
        (LinearMap.ker (W.map f9).mulVecLin).toAddSubgroup
      have h2 := Nat.card_congr ((W.map f9).mulVecLin.quotKerEquivRange).toEquiv
      have hq : Nat.card ((Fin 44 → ZMod 9) ⧸ (LinearMap.ker (W.map f9).mulVecLin).toAddSubgroup) = 9 := by
        change Nat.card ((Fin 44 → ZMod 9) ⧸ LinearMap.ker (W.map f9).mulVecLin) = 9
        rw [h2, hrcard_W]
      rw [hq, htot] at h1
      have h44 : 9 ^ 44 = 9 * 9 ^ 43 := by ring
      rw [h44] at h1
      exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) h1).symm
    have hcard_le : Nat.card (LinearMap.range (G_L.map f9).mulVecLin) ≤ 9 ^ 43 := by
      rw [← hcard_ker]; exact Nat.card_mono (Set.toFinite _) hsub
    have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (LinearMap.range (G_L.map f9).mulVecLin).toAddSubgroup
    have hq_ge : 9 ≤ Nat.card ((Fin 44 → ZMod 9) ⧸ LinearMap.range (G_L.map f9).mulVecLin) := by
      have h1 : Nat.card ((Fin 44 → ZMod 9) ⧸ LinearMap.range (G_L.map f9).mulVecLin) *
          Nat.card (LinearMap.range (G_L.map f9).mulVecLin) = 9 ^ 44 := hmul.symm.trans htot
      by_contra hlt; push Not at hlt
      have hlt2 : Nat.card ((Fin 44 → ZMod 9) ⧸ LinearMap.range (G_L.map f9).mulVecLin) *
          Nat.card (LinearMap.range (G_L.map f9).mulVecLin) < 9 * 9 ^ 43 :=
        Nat.mul_lt_mul_of_lt_of_le' hlt hcard_le Nat.card_pos
      have h44 : 9 * 9 ^ 43 = 9 ^ 44 := by ring
      omega
    have hq_dvd : Nat.card ((Fin 44 → ZMod 9) ⧸ LinearMap.range (G_L.map f9).mulVecLin) ∣ 3 ^ 88 := by
      have h1 : Nat.card ((Fin 44 → ZMod 9) ⧸ LinearMap.range (G_L.map f9).mulVecLin) *
          Nat.card (LinearMap.range (G_L.map f9).mulVecLin) = 3 ^ 88 := by
        have h388 : (3 : ℕ) ^ 88 = 9 ^ 44 := by
          rw [show (88 : ℕ) = 2 * 44 by rfl, pow_mul]; norm_num
        rw [h388]; exact hmul.symm.trans htot
      exact ⟨_, h1.symm⟩
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hq_dvd
    have ht2 : 2 ≤ t := by
      rw [ht] at hq_ge
      by_contra hlt; interval_cases t <;> omega
    have h9_coker : 9 ∣ Nat.card ((Fin 44 → ZMod 9) ⧸ LinearMap.range (G_L.map f9).mulVecLin) := by
      rw [ht]
      exact ⟨3 ^ (t - 2), by rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le ht2]⟩
    exact h9_coker.trans hdiv
  obtain ⟨g7, hg7⟩ := h9_dvd_GL
  obtain ⟨w7, hw7⟩ := h9_43_dvd_W
  have hprodN : G_L.det.natAbs * W.det.natAbs = 9 ^ 44 * 7 ^ 44 := by
    have h1 := congrArg Int.natAbs hdet_prod
    rw [Int.natAbs_mul, Int.natAbs_pow] at h1
    rw [h1, show (63 : ℤ).natAbs = 9 * 7 by rfl, mul_pow]
  have hgw7 : g7 * w7 = 7 ^ 44 := by
    rw [hg7, hw7] at hprodN
    have h1 : 9 ^ 44 * (g7 * w7) = 9 ^ 44 * 7 ^ 44 := by
      have h9 : 9 * 9 ^ 43 = 9 ^ 44 := by ring
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 9 ^ 44) h1
  obtain ⟨b, hb_le, hgb⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp ⟨w7, hgw7.symm⟩
  have hG_L_det : G_L.det = 9 * 7 ^ b := by
    have h1 : (G_L.det.natAbs : ℤ) = G_L.det := Int.natAbs_of_nonneg hG_L_det_pos.le
    rw [← h1, hg7, hgb]; push_cast; rfl
  have hW_det : W.det = 9 ^ 43 * 7 ^ (44 - b) := by
    have h63 : (63 : ℤ) ^ 44 = (9 * 7 ^ b) * (9 ^ 43 * 7 ^ (44 - b)) := by
      have h1 : (9 : ℤ) * 9 ^ 43 = 9 ^ 44 := by ring
      have h2 : (7 : ℤ) ^ b * 7 ^ (44 - b) = 7 ^ 44 := by
        rw [← pow_add, Nat.add_sub_of_le hb_le]
      calc (63 : ℤ) ^ 44 = (9 * 7 : ℤ) ^ 44 := by norm_num
        _ = 9 ^ 44 * 7 ^ 44 := mul_pow 9 7 44
        _ = (9 * 9 ^ 43) * (7 ^ b * 7 ^ (44 - b)) := by rw [h1, h2]
        _ = (9 * 7 ^ b) * (9 ^ 43 * 7 ^ (44 - b)) := by ring
    rw [hG_L_det] at hdet_prod
    exact mul_left_cancel₀ (by positivity : (9 : ℤ) * 7 ^ b ≠ 0) (hdet_prod.trans h63)
  have hW_mod9 : ∀ i j : Fin 44, (W i j : ZMod 9) = (c i : ZMod 9) * (c j : ZMod 9) := by
    intro i j
    have h1 : W.map f9 = V.map f9 * (J99.map f9) * (V.map f9)ᵀ := by
      rw [hW_eq, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hM_mod9]
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.map_apply, f9, Int.coe_castRingHom, Matrix.mul_apply, Matrix.transpose_apply,
      J99, Matrix.of_apply, Int.cast_one] at hij
    rw [hij]
    have hci : (c i : ZMod 9) = ∑ k : Fin 99, (V i k : ZMod 9) := by simp [c, Matrix.mulVec, dotProduct]
    have hcj : (c j : ZMod 9) = ∑ k : Fin 99, (V j k : ZMod 9) := by simp [c, Matrix.mulVec, dotProduct]
    rw [hci, hcj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  have hex_i0 : ∃ i₀ : Fin 44, ¬ ((3 : ℤ) ∣ c i₀) := by
    by_contra hall; push Not at hall
    have hW9_0 : W.map f9 = 0 := by
      ext i j
      simp only [Matrix.map_apply, f9, Int.coe_castRingHom, Matrix.zero_apply]
      rw [hW_mod9 i j]
      obtain ⟨a, ha⟩ := hall i; obtain ⟨d, hd⟩ := hall j
      rw [ha, hd]; push_cast
      have h33 : (3 : ZMod 9) * 3 = 0 := by decide
      calc (3 : ZMod 9) * (a : ZMod 9) * ((3 : ZMod 9) * (d : ZMod 9))
          = ((3 : ZMod 9) * 3) * ((a : ZMod 9) * (d : ZMod 9)) := by ring
        _ = 0 := by rw [h33, zero_mul]
    rw [hW9_0, Matrix.mulVecLin_zero, LinearMap.range_zero] at hrcard_W
    have h1 : Nat.card (⊥ : Submodule (ZMod 9) (Fin 44 → ZMod 9)) = 1 := Nat.card_unique
    omega
  obtain ⟨i₀, hc_i0⟩ := hex_i0
  have hW_i0 : ¬ ((3 : ℤ) ∣ W i₀ i₀) := by
    intro h3W
    have hmod3 : (W i₀ i₀ : ZMod 3) = (c i₀ : ZMod 3) * (c i₀ : ZMod 3) := by
      have h := congrArg (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) (hW_mod9 i₀ i₀)
      simpa using h
    have h0 : (W i₀ i₀ : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3W
    rw [h0] at hmod3
    have hc3_0 : (c i₀ : ZMod 3) = 0 :=
      (by decide : ∀ x : ZMod 3, (0 : ZMod 3) = x * x → x = 0) _ hmod3
    exact hc_i0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hc3_0)
  have hrank_MW : rankMod7 (M63 A) = rankMod7 W := by
    apply le_antisymm
    · have hM7 : (M63 A).map (Int.cast : ℤ → ZMod 7) =
          (U.map (Int.cast : ℤ → ZMod 7)) * (W.map (Int.cast : ℤ → ZMod 7)) *
            (U.map (Int.cast : ℤ → ZMod 7))ᵀ := by
        rw [hM_eq]
        change (U * W * Uᵀ).map (Int.castRingHom (ZMod 7)) = _
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]; rfl
      unfold rankMod7; rw [hM7]
      exact (finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)
    · have hW7 : W.map (Int.cast : ℤ → ZMod 7) =
          (V.map (Int.cast : ℤ → ZMod 7)) * ((M63 A).map (Int.cast : ℤ → ZMod 7)) *
            (V.map (Int.cast : ℤ → ZMod 7))ᵀ := by
        rw [hW_eq]
        change (V * M63 A * Vᵀ).map (Int.castRingHom (ZMod 7)) = _
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]; rfl
      unfold rankMod7; rw [hW7]
      exact (finrank_range_mul_le_left _ _).trans (finrank_range_mul_le_right _ _)
  have hmil_L := milgram_rank44_det9_pow7 G_L W b i₀ hG_L_symm hW_symm hG_L_even hW_even
    hG_L_pos hG_LW hG_L_det hW_i0
  have hb_eq : b = rankMod7 (M63 A) := by rw [hrank_MW, hmil_L.2.1]
  exact ⟨{
    U := U, V := V, G_L := G_L, W := W, b := b, i₀ := i₀,
    hVU := hVU, hMU := hMU, hM_eq := hM_eq, hG_L_eq := hG_L_eq, hW_eq := hW_eq,
    hG_L_symm := hG_L_symm, hW_symm := hW_symm, hG_L_even := hG_L_even, hW_even := hW_even,
    hG_L_pos := hG_L_pos, hW_pos := hW_pos, hWG_L := hWG_L, hG_LW := hG_LW,
    hb_le := hb_le, hG_L_det := hG_L_det, hW_det := hW_det, hb_eq := hb_eq,
    hc_i0 := hc_i0, hW_i0 := hW_i0 }⟩

/-- Existence of the saturated rank-44 eigenlattice system for any `Matrix99.ConwayAdj A`. -/
theorem exists_full99LatticeSystem {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) :
    Nonempty (Full99LatticeSystem A) := by
  let M := M63 A
  have hMsym : Mᵀ = M := (M63_isSymm hA).eq
  have hMsq : M * M = (63 : ℤ) • M := M63_sq hA
  obtain ⟨a, U0, V0, hVU0, hAU0, hUV0⟩ :=
    exists_kernel_basis (M - (63 : ℤ) • (1 : Matrix (Fin 99) (Fin 99) ℤ))
  have hMU0 : M * U0 = (63 : ℤ) • U0 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hAU0
    exact sub_eq_zero.mp hAU0
  have hAM : (M - (63 : ℤ) • (1 : Matrix (Fin 99) (Fin 99) ℤ)) * M = 0 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hMsq, sub_self]
  have hUVM : U0 * V0 * M = M := by
    ext i j
    have hcol : (M - (63 : ℤ) • (1 : Matrix (Fin 99) (Fin 99) ℤ)) *ᵥ (M *ᵥ Pi.single j 1) = 0 := by
      rw [mulVec_mulVec, hAM, zero_mulVec]
    have hi := congrFun (hUV0 (M *ᵥ Pi.single j 1) hcol) i
    have h1 : (U0 *ᵥ (V0 *ᵥ (M *ᵥ Pi.single j 1))) i = (U0 * V0 * M) i j := by
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_single]; simp
    have h2 : (M *ᵥ Pi.single j 1) i = M i j := by rw [mulVec_single]; simp
    rw [← h1, hi, h2]
  have hMVU : M * V0ᵀ * U0ᵀ = M := by
    have ht := congrArg Matrix.transpose hUVM
    simpa [Matrix.transpose_mul, Matrix.mul_assoc, hMsym] using ht
  let W0 : Matrix (Fin a) (Fin a) ℤ := V0 * M * V0ᵀ
  have hM0 : M = U0 * W0 * U0ᵀ := by
    calc M = M * V0ᵀ * U0ᵀ := hMVU.symm
      _ = (U0 * V0 * M) * V0ᵀ * U0ᵀ := by rw [hUVM]
      _ = U0 * W0 * U0ᵀ := by simp only [W0, Matrix.mul_assoc]
  have hW0UtU : W0 * (U0ᵀ * U0) = (63 : ℤ) • (1 : Matrix (Fin a) (Fin a) ℤ) := by
    calc W0 * (U0ᵀ * U0)
        = V0 * (M * V0ᵀ * U0ᵀ) * U0 := by simp only [W0, Matrix.mul_assoc]
      _ = V0 * M * U0 := by rw [hMVU]
      _ = V0 * (M * U0) := by rw [Matrix.mul_assoc]
      _ = V0 * ((63 : ℤ) • U0) := by rw [hMU0]
      _ = (63 : ℤ) • (V0 * U0) := by rw [Matrix.mul_smul]
      _ = (63 : ℤ) • 1 := by rw [hVU0]
  have ha_eq : a = 44 := by
    have htr0 : M.trace = (a : ℤ) * 63 := by
      calc M.trace = (U0 * (W0 * U0ᵀ)).trace := by rw [hM0, Matrix.mul_assoc]
        _ = ((W0 * U0ᵀ) * U0).trace := Matrix.trace_mul_comm U0 (W0 * U0ᵀ)
        _ = (W0 * (U0ᵀ * U0)).trace := by rw [Matrix.mul_assoc]
        _ = ((63 : ℤ) • (1 : Matrix (Fin a) (Fin a) ℤ)).trace := by rw [hW0UtU]
        _ = (a : ℤ) * 63 := by simp [Matrix.trace, Matrix.diag]
    have htrM : M.trace = 44 * 63 := M63_trace hA
    have hza : (a : ℤ) = 44 := mul_right_cancel₀ (by decide : (63 : ℤ) ≠ 0) (htr0.symm.trans htrM)
    exact_mod_cast hza
  subst ha_eq
  exact mkSystem_of_factors hA U0 V0 (U0ᵀ * U0) W0 hVU0 hMU0 hM0 rfl rfl hW0UtU

/-- Canonical choice of `Full99LatticeSystem A` from `Matrix99.ConwayAdj A`. -/
noncomputable def mkFull99LatticeSystem {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) :
    Full99LatticeSystem A :=
  Classical.choice (exists_full99LatticeSystem hA)

private lemma det_sublattice_P {n : ℕ} (i₀ : Fin n) (a : Fin n → ℤ) :
    (Matrix.of fun i j : Fin n =>
      if j = i₀ then (if i = i₀ then (9 : ℤ) else 0)
      else if i = j then 1
      else if i = i₀ then a j else 0).det = 9 := by
  let P : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    if j = i₀ then (if i = i₀ then (9 : ℤ) else 0)
    else if i = j then 1
    else if i = i₀ then a j else 0
  change P.det = 9
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hdiag : P i₀ i₀ = 9 := by simp [P]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, P i i = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [P, hne]
    rw [hdiag, hrest, mul_one]
  · intro σ _ hσ
    suffices h0 : ∏ i : Fin n, P (σ i) i = 0 by rw [h0, mul_zero]
    by_cases hfix : σ i₀ = i₀
    · have hne_ex : ∃ j : Fin n, σ j ≠ j := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      obtain ⟨j, hj⟩ := hne_ex
      have hji0 : j ≠ i₀ := fun h => hj (by rw [h, hfix])
      have hσji0 : σ j ≠ i₀ := fun h => hji0 (σ.injective (h.trans hfix.symm))
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [P, hji0, hj, hσji0])
    · exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [P, hfix])
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Double-Sided Milgram Theorem (Involution-Free, on `M63 A`):**
    For ANY `A : Matrix99 Nat` satisfying `Matrix99.ConwayAdj A` (with NO automorphism hypothesis),
    let `b = rankMod7 (M63 A)`. Then `b` is EVEN, `2 ≤ b`, and `b ≤ 42`. -/
theorem full99_double_sided_milgram {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) :
    Even (rankMod7 (M63 A)) ∧ 2 ≤ rankMod7 (M63 A) ∧ rankMod7 (M63 A) ≤ 42 := by
  let sys := mkFull99LatticeSystem hA
  have hL := milgram_rank44_det9_pow7 sys.G_L sys.W sys.b sys.i₀
    sys.hG_L_symm sys.hW_symm sys.hG_L_even sys.hW_even sys.hG_L_pos
    sys.hG_LW sys.hG_L_det sys.hW_i0
  let c : Fin 44 → ℤ := sys.V.mulVec (fun _ => 1)
  have hcop9 : IsCoprime (c sys.i₀) 9 := by
    have h3 : IsCoprime (c sys.i₀) 3 := (Int.prime_three.coprime_iff_not_dvd.mpr sys.hc_i0).symm
    rw [show (9 : ℤ) = 3 ^ 2 by norm_num]; exact h3.pow_right
  obtain ⟨uinv, k9, huinv⟩ := hcop9
  have huinv9 : 1 - c sys.i₀ * uinv = 9 * k9 := by linarith
  let P : Matrix (Fin 44) (Fin 44) ℤ := Matrix.of fun i j =>
    if j = sys.i₀ then (if i = sys.i₀ then 9 else 0)
    else if i = j then 1
    else if i = sys.i₀ then -(c j * uinv) else 0
  let Padj : Matrix (Fin 44) (Fin 44) ℤ := Matrix.of fun i j =>
    if i = sys.i₀ then (if j = sys.i₀ then 1 else c j * uinv)
    else if i = j then 9 else 0
  have hP_det : P.det = 9 := det_sublattice_P sys.i₀ (fun j => -(c j * uinv))
  have hPadj_mul_P : Padj * P = (9 : ℤ) • 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hi : i = sys.i₀
    · subst hi
      by_cases hj : j = sys.i₀
      · subst hj
        rw [Finset.sum_eq_single sys.i₀]
        · simp [Padj, P]
        · intro k _ hk; simp [P, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg (Ne.symm hj), mul_zero]
        have hsum : ∑ k : Fin 44, Padj sys.i₀ k * P k j =
            Padj sys.i₀ sys.i₀ * P sys.i₀ j + Padj sys.i₀ j * P j j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sys.i₀)]
          congr 1
          rw [Finset.sum_eq_single j]
          · intro k hk hkj
            have hki0 : k ≠ sys.i₀ := (Finset.mem_erase.mp hk).1
            simp [P, hj, hkj, hki0]
          · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hmem
        rw [hsum]; simp [Padj, P, hj, Ne.symm hj]
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp [Padj, P, hi]
        · by_cases hj : j = sys.i₀
          · subst hj; simp [Padj, P, hi]
          · simp [Padj, P, hi, hj, hij]
      · intro k _ hki; simp [Padj, hi, Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hP_mul_Padj : P * Padj = (9 : ℤ) • 1 := by
    have hq : toQ Padj * toQ P = (9 : ℚ) • 1 := by
      rw [← toQ_mul, hPadj_mul_P, toQ_smul, toQ_one]; norm_num
    have h1 : ((9 : ℚ)⁻¹ • toQ Padj) * toQ P = 1 := by
      rw [Matrix.smul_mul, hq, smul_smul]; norm_num
    have h2 : toQ P * ((9 : ℚ)⁻¹ • toQ Padj) = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1
    have h3 : toQ P * toQ Padj = (9 : ℚ) • 1 := by
      rw [Matrix.mul_smul] at h2
      have := congrArg ((9 : ℚ) • ·) h2
      rw [smul_smul] at this; norm_num at this; exact this
    have h4 : toQ (P * Padj) = toQ ((9 : ℤ) • (1 : Matrix (Fin 44) (Fin 44) ℤ)) := by
      rw [toQ_mul, h3, toQ_smul, toQ_one]; norm_num
    ext i j
    have hij := congrFun (congrFun h4 i) j
    have hij' : ((P * Padj) i j : ℚ) = (((9 : ℤ) • (1 : Matrix (Fin 44) (Fin 44) ℤ)) i j : ℚ) := hij
    exact_mod_cast hij'
  let q_col : Fin 44 → ℤ := fun j => if j = sys.i₀ then c sys.i₀ else c j * k9
  have hc_dot_P : ∀ j : Fin 44, ∑ k : Fin 44, c k * P k j = 9 * q_col j := by
    intro j
    by_cases hj : j = sys.i₀
    · subst hj
      rw [Finset.sum_eq_single sys.i₀]
      · simp [P, q_col]; ring
      · intro k _ hk; simp [P, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsum : ∑ k : Fin 44, c k * P k j = c sys.i₀ * P sys.i₀ j + c j * P j j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sys.i₀)]
        congr 1
        rw [Finset.sum_eq_single j]
        · intro k hk hkj
          have hki0 : k ≠ sys.i₀ := (Finset.mem_erase.mp hk).1
          simp [P, hj, hkj, hki0]
        · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hmem
      have hPi0 : P sys.i₀ j = -(c j * uinv) := by simp [P, hj, Ne.symm hj]
      have hPjj : P j j = 1 := by simp [P, hj]
      rw [hsum, hPi0, hPjj]
      simp only [q_col, hj, ↓reduceIte]
      have h1 : c sys.i₀ * -(c j * uinv) + c j * 1 = c j * (1 - c sys.i₀ * uinv) := by ring
      rw [h1, huinv9]; ring
  let Z : Matrix (Fin 99) (Fin 44) ℤ := sys.Vᵀ * P
  let G_N : Matrix (Fin 44) (Fin 44) ℤ := Matrix.of fun i j =>
    (3 * (Zᵀ * Z) i j - (Zᵀ * AZ A * Z) i j) + 9 * q_col i * q_col j
  have h9GN : (9 : ℤ) • G_N = Pᵀ * sys.W * P := by
    ext i j
    have hPZ : ∀ l : Fin 44, ∑ a : Fin 99, Z a l = 9 * q_col l := fun l => by
      have h1 : ∑ a : Fin 99, Z a l = ∑ k : Fin 44, c k * P k l := by
        simp only [Z, c, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          mul_one, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [h1, hc_dot_P l]
    have hPWP : (Pᵀ * sys.W * P) i j = (Zᵀ * M63 A * Z) i j := by
      have : Pᵀ * sys.W * P = Zᵀ * M63 A * Z := by
        rw [sys.hW_eq]; simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [this]
    rw [hPWP]
    have hM63_exp : Zᵀ * M63 A * Z =
        (27 : ℤ) • (Zᵀ * Z) - (9 : ℤ) • (Zᵀ * AZ A * Z) + Zᵀ * J99 * Z := by
      unfold M63
      rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one]
    have hZJ : (Zᵀ * J99 * Z) i j = (∑ a : Fin 99, Z a i) * (∑ b : Fin 99, Z b j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, J99, Matrix.of_apply, mul_one,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    rw [hM63_exp]
    simp only [Matrix.smul_apply, G_N, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul, hZJ, hPZ i, hPZ j]
    ring
  have hG_N_symm : G_N.IsSymm := by
    rw [Matrix.IsSymm]
    ext i j
    have ht : ((9 : ℤ) • G_N)ᵀ = (9 : ℤ) • G_N := by
      rw [h9GN, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        sys.hW_symm.eq, Matrix.mul_assoc]
    have h9 : (9 : ℤ) * G_N j i = (9 : ℤ) * G_N i j := by
      have := congrFun (congrFun ht i) j
      rw [Matrix.transpose_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at this
      exact this
    exact mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0) h9
  have hG_N_pos : ∀ v : Fin 44 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G_N.mulVec v := by
    intro v hv
    have hPv_ne : P *ᵥ v ≠ 0 := fun h0 => hv (by
      have h1 := congrArg Padj.mulVec h0
      rw [mulVec_mulVec, hPadj_mul_P, smul_mulVec, one_mulVec, mulVec_zero] at h1
      ext i
      have hi := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (by decide))
    have h9 : 9 * (v ⬝ᵥ G_N.mulVec v) = (P *ᵥ v) ⬝ᵥ sys.W.mulVec (P *ᵥ v) := by
      calc 9 * (v ⬝ᵥ G_N.mulVec v)
          = v ⬝ᵥ ((9 : ℤ) • G_N).mulVec v := by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        _ = v ⬝ᵥ (Pᵀ * sys.W * P).mulVec v := by rw [h9GN]
        _ = (P *ᵥ v) ⬝ᵥ (sys.W * P).mulVec v := by
            rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        _ = (P *ᵥ v) ⬝ᵥ sys.W.mulVec (P *ᵥ v) := by rw [mulVec_mulVec]
    have hpos := sys.hW_pos (P *ᵥ v) hPv_ne
    omega
  have hG_N_even : ∀ i : Fin 44, Even (G_N i i) := fun i => by
    have h9even : Even (9 * G_N i i) := by
      have h1 : 9 * G_N i i = (P.mulVec (Pi.single i 1)) ⬝ᵥ sys.W.mulVec (P.mulVec (Pi.single i 1)) := by
        have hdiag := congrFun (congrFun h9GN i) i
        simp only [Matrix.smul_apply, smul_eq_mul] at hdiag
        rw [hdiag]
        have : (Pᵀ * sys.W * P) i i = (Pi.single i 1) ⬝ᵥ (Pᵀ * sys.W * P).mulVec (Pi.single i 1) := by
          simp [Matrix.mulVec_single]
        rw [this, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec]
      rw [h1]; exact Matrix.quad_even_of_symm_diag_even sys.W sys.hW_symm sys.hW_even _
    rcases Int.even_or_odd (G_N i i) with hev | hodd
    · exact hev
    · exact absurd h9even (Int.not_even_iff_odd.mpr ((by decide : Odd (9 : ℤ)).mul hodd))
  have hG_N_det : G_N.det = 9 * 7 ^ (44 - sys.b) := by
    have h1 := congrArg Matrix.det h9GN
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hP_det, sys.hW_det] at h1
    have h2 : (9 : ℤ) ^ 44 * G_N.det = (9 : ℤ) ^ 44 * (9 * 7 ^ (44 - sys.b)) := by rw [h1]; ring
    exact mul_left_cancel₀ (by positivity : (9 : ℤ) ^ 44 ≠ 0) h2
  have hcGL_dvd9 : ∀ j : Fin 44, (9 : ℤ) ∣ ∑ k : Fin 44, c k * sys.G_L k j := by
    intro j
    have hWG_j := congrFun (congrFun sys.hWG_L sys.i₀) j
    have hW_mod9 : ∀ k : Fin 44, (sys.W sys.i₀ k : ZMod 9) = (c sys.i₀ : ZMod 9) * (c k : ZMod 9) := by
      intro k
      let f9 : ℤ →+* ZMod 9 := Int.castRingHom (ZMod 9)
      have hM_mod9 : (M63 A).map f9 = J99.map f9 := by
        ext a b
        simp only [M63, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, J99, Matrix.of_apply, smul_eq_mul, f9, Int.coe_castRingHom,
          Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        have h27 : (27 : ZMod 9) = 0 := by decide
        have h9 : (9 : ZMod 9) = 0 := by decide
        rw [h27, h9]; simp
      have h1 : sys.W.map f9 = sys.V.map f9 * J99.map f9 * (sys.V.map f9)ᵀ := by
        rw [sys.hW_eq, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hM_mod9]
      have hik := congrFun (congrFun h1 sys.i₀) k
      simp only [Matrix.map_apply, f9, Int.coe_castRingHom, Matrix.mul_apply, Matrix.transpose_apply,
        J99, Matrix.of_apply, Int.cast_one] at hik
      rw [hik]
      have hci : (c sys.i₀ : ZMod 9) = ∑ a : Fin 99, (sys.V sys.i₀ a : ZMod 9) := by
        simp [c, Matrix.mulVec, dotProduct]
      have hck : (c k : ZMod 9) = ∑ a : Fin 99, (sys.V k a : ZMod 9) := by
        simp [c, Matrix.mulVec, dotProduct]
      rw [hci, hck, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by simp [mul_comm]
    have h0_mod9 : ((c sys.i₀ : ZMod 9) * ((∑ k : Fin 44, c k * sys.G_L k j : ℤ) : ZMod 9)) = 0 := by
      have hmul0 : ((sys.W * sys.G_L) sys.i₀ j : ZMod 9) = 0 := by
        rw [hWG_j]; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> decide
      rw [← hmul0]
      simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [hW_mod9 k, mul_assoc]
    have hsum0 : ((∑ k : Fin 44, c k * sys.G_L k j : ℤ) : ZMod 9) = 0 := by
      have hu : (uinv : ZMod 9) * (c sys.i₀ : ZMod 9) = 1 := by
        have h := congrArg (Int.cast : ℤ → ZMod 9) huinv9
        simp only [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_ofNat] at h
        have h90 : (9 : ZMod 9) = 0 := by decide
        rw [h90, zero_mul] at h
        linear_combination -(sub_eq_zero.mp h)
      have h := congrArg ((uinv : ZMod 9) * ·) h0_mod9
      rw [← mul_assoc, hu, one_mul, mul_zero] at h; exact h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp hsum0
  have hPadjGL_dvd9 : ∀ i j : Fin 44, (9 : ℤ) ∣ (Padj * sys.G_L) i j := by
    intro i j
    by_cases hi : i = sys.i₀
    · subst hi
      rw [show (9 : ℤ) = ((9 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hrow_mod9 : ∀ k : Fin 44, (Padj sys.i₀ k : ZMod 9) = (uinv : ZMod 9) * (c k : ZMod 9) := by
        intro k
        by_cases hk : k = sys.i₀
        · subst hk
          simp only [Padj, Matrix.of_apply, ↓reduceIte, Int.cast_one]
          have h := congrArg (Int.cast : ℤ → ZMod 9) huinv9
          simp only [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_ofNat] at h
          have h90 : (9 : ZMod 9) = 0 := by decide
          rw [h90, zero_mul] at h
          linear_combination sub_eq_zero.mp h
        · simp [Padj, hk, mul_comm]
      have hsum : ((Padj * sys.G_L) sys.i₀ j : ZMod 9) =
          (uinv : ZMod 9) * ((∑ k : Fin 44, c k * sys.G_L k j : ℤ) : ZMod 9) := by
        simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [hrow_mod9 k, mul_assoc]
      rw [hsum, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr (hcGL_dvd9 j), mul_zero]
    · refine ⟨sys.G_L i j, ?_⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [Padj, hi]
      · intro k _ hki; simp [Padj, hi, Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hPGP_dvd9 : ∀ i j : Fin 44, (9 : ℤ) ∣ (Padj * sys.G_L * Padjᵀ) i j := fun i j => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (hPadjGL_dvd9 i k) _
  let B_N : Matrix (Fin 44) (Fin 44) ℤ := Matrix.of fun i j => (Padj * sys.G_L * Padjᵀ) i j / 9
  have h9BN : (9 : ℤ) • B_N = Padj * sys.G_L * Padjᵀ := by
    ext i j
    simp only [Matrix.smul_apply, B_N, Matrix.of_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel' (hPGP_dvd9 i j)
  have hB_N_symm : B_N.IsSymm := by
    rw [Matrix.IsSymm]
    ext i j
    have ht : ((9 : ℤ) • B_N)ᵀ = (9 : ℤ) • B_N := by
      rw [h9BN, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        sys.hG_L_symm.eq, Matrix.mul_assoc]
    have h9 : (9 : ℤ) * B_N j i = (9 : ℤ) * B_N i j := by
      have := congrFun (congrFun ht i) j
      rw [Matrix.transpose_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at this
      exact this
    exact mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0) h9
  have hB_N_even : ∀ i : Fin 44, Even (B_N i i) := fun i => by
    have h9even : Even (9 * B_N i i) := by
      have hdiag := congrFun (congrFun h9BN i) i
      simp only [Matrix.smul_apply, smul_eq_mul] at hdiag
      rw [hdiag]
      have : (Padj * sys.G_L * Padjᵀ) i i =
          (Padjᵀ.mulVec (Pi.single i 1)) ⬝ᵥ sys.G_L.mulVec (Padjᵀ.mulVec (Pi.single i 1)) := by
        have h1 : (Padj * sys.G_L * Padjᵀ) i i =
            (Pi.single i 1) ⬝ᵥ (Padj * sys.G_L * Padjᵀ).mulVec (Pi.single i 1) := by
          simp [Matrix.mulVec_single]
        rw [h1, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, mulVec_mulVec]
        have hv : (Pi.single i (1 : ℤ)) ᵥ* Padj = Padjᵀ *ᵥ Pi.single i 1 := by
          rw [← vecMul_transpose]; rfl
        rw [hv]
      rw [this]
      exact Matrix.quad_even_of_symm_diag_even sys.G_L sys.hG_L_symm sys.hG_L_even _
    rcases Int.even_or_odd (B_N i i) with hev | hodd
    · exact hev
    · exact absurd h9even (Int.not_even_iff_odd.mpr ((by decide : Odd (9 : ℤ)).mul hodd))
  have hGN_BN : G_N * B_N = (63 : ℤ) • 1 := by
    have h81 : (81 : ℤ) • (G_N * B_N) = (81 : ℤ) • ((63 : ℤ) • (1 : Matrix (Fin 44) (Fin 44) ℤ)) := by
      calc (81 : ℤ) • (G_N * B_N)
          = ((9 : ℤ) • G_N) * ((9 : ℤ) • B_N) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
        _ = (Pᵀ * sys.W * P) * (Padj * sys.G_L * Padjᵀ) := by rw [h9GN, h9BN]
        _ = Pᵀ * sys.W * (P * Padj) * sys.G_L * Padjᵀ := by simp only [Matrix.mul_assoc]
        _ = Pᵀ * sys.W * ((9 : ℤ) • 1) * sys.G_L * Padjᵀ := by rw [hP_mul_Padj]
        _ = (9 : ℤ) • (Pᵀ * (sys.W * sys.G_L) * Padjᵀ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = (9 : ℤ) • (Pᵀ * ((63 : ℤ) • 1) * Padjᵀ) := by rw [sys.hWG_L]
        _ = (9 * 63 : ℤ) • (Pᵀ * Padjᵀ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
        _ = (9 * 63 : ℤ) • (Padj * P)ᵀ := by rw [← Matrix.transpose_mul]
        _ = (9 * 63 : ℤ) • ((9 : ℤ) • 1)ᵀ := by rw [hPadj_mul_P]
        _ = (81 : ℤ) • ((63 : ℤ) • 1) := by
            rw [Matrix.transpose_smul, Matrix.transpose_one, smul_smul, smul_smul]; norm_num
    ext i j
    have hij := congrFun (congrFun h81 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ (by decide : (81 : ℤ) ≠ 0) hij
  have hBN_off_dvd9 : ∀ i j : Fin 44, (i ≠ sys.i₀ ∨ j ≠ sys.i₀) → (9 : ℤ) ∣ B_N i j := by
    intro i j hij
    suffices h81 : (81 : ℤ) ∣ (Padj * sys.G_L * Padjᵀ) i j by
      obtain ⟨t, ht⟩ := h81
      refine ⟨t, ?_⟩
      have h9 := congrFun (congrFun h9BN i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at h9
      linarith
    rcases hij with hi | hj
    · have h1 : (Padj * sys.G_L * Padjᵀ) i j = 9 * (Padj * sys.G_L) j i := by
        have hsym : (sys.G_L * Padjᵀ) i j = (Padj * sys.G_L) j i := by
          have := congrFun (congrFun (Matrix.transpose_mul Padj sys.G_L) i) j
          simpa [sys.hG_L_symm.eq] using this.symm
        rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [Padj, hi, hsym]
        · intro k _ hki; simp [Padj, hi, Ne.symm hki]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]; obtain ⟨t, ht⟩ := hPadjGL_dvd9 j i; exact ⟨t, by rw [ht]; ring⟩
    · have h1 : (Padj * sys.G_L * Padjᵀ) i j = 9 * (Padj * sys.G_L) i j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [Padj, hj, mul_comm]
        · intro k _ hkj; simp [Padj, hj, Ne.symm hkj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]; obtain ⟨t, ht⟩ := hPadjGL_dvd9 i j; exact ⟨t, by rw [ht]; ring⟩
  have hBN_i0 : ¬ ((3 : ℤ) ∣ B_N sys.i₀ sys.i₀) := by
    intro h3BN
    let B_N' : Matrix (Fin 44) (Fin 44) ℤ := Matrix.of fun i j =>
      if i = sys.i₀ then B_N i j else B_N i j / 9
    let D9 : Matrix (Fin 44) (Fin 44) ℤ := diagonal fun i => if i = sys.i₀ then (1 : ℤ) else 9
    have hBN_fac : B_N = D9 * B_N' := by
      ext i j
      simp only [D9, diagonal_mul, B_N', Matrix.of_apply]
      by_cases hi : i = sys.i₀
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        exact (Int.mul_ediv_cancel' (hBN_off_dvd9 i j (Or.inl hi))).symm
    have hD9_det : D9.det = 9 ^ 43 := by
      rw [det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ sys.i₀)]
      have h1 : (if sys.i₀ = sys.i₀ then (1 : ℤ) else 9) = 1 := if_pos rfl
      have h2 : ∏ i ∈ Finset.univ.erase sys.i₀, (if i = sys.i₀ then (1 : ℤ) else 9) = 9 ^ 43 := by
        have hconst : ∀ i ∈ Finset.univ.erase sys.i₀, (if i = sys.i₀ then (1 : ℤ) else 9) = 9 :=
          fun i hi => if_neg (Finset.mem_erase.mp hi).1
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [h1, h2, one_mul]
    have hBN_det : B_N.det = 9 ^ 43 * 7 ^ sys.b := by
      have hprod := congrArg Matrix.det hGN_BN
      rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, hG_N_det] at hprod
      have h63 : (63 : ℤ) ^ 44 = (9 * 7 ^ (44 - sys.b)) * (9 ^ 43 * 7 ^ sys.b) := by
        have h1 : (9 : ℤ) * 9 ^ 43 = 9 ^ 44 := by ring
        have h2 : (7 : ℤ) ^ (44 - sys.b) * 7 ^ sys.b = 7 ^ 44 := by
          rw [← pow_add, Nat.sub_add_cancel sys.hb_le]
        calc (63 : ℤ) ^ 44 = (9 * 7 : ℤ) ^ 44 := by norm_num
          _ = 9 ^ 44 * 7 ^ 44 := mul_pow 9 7 44
          _ = (9 * 9 ^ 43) * (7 ^ (44 - sys.b) * 7 ^ sys.b) := by rw [h1, h2]
          _ = (9 * 7 ^ (44 - sys.b)) * (9 ^ 43 * 7 ^ sys.b) := by ring
      exact mul_left_cancel₀ (by positivity : (9 : ℤ) * 7 ^ (44 - sys.b) ≠ 0) (hprod.trans h63)
    have hBN'_det : B_N'.det = 7 ^ sys.b := by
      have h := congrArg Matrix.det hBN_fac
      rw [Matrix.det_mul, hD9_det, hBN_det] at h
      exact mul_left_cancel₀ (by positivity : (9 : ℤ) ^ 43 ≠ 0) h.symm
    have hrow0 : ∀ j : Fin 44, (3 : ℤ) ∣ B_N' sys.i₀ j := fun j => by
      simp only [B_N', Matrix.of_apply, ↓reduceIte]
      by_cases hj : j = sys.i₀
      · subst hj; exact h3BN
      · exact (by decide : (3 : ℤ) ∣ 9).trans (hBN_off_dvd9 sys.i₀ j (Or.inr hj))
    have h3det : (3 : ℤ) ∣ B_N'.det := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hmap : (B_N'.map (Int.castRingHom (ZMod 3))).det = (B_N'.det : ZMod 3) :=
        (RingHom.map_det (Int.castRingHom (ZMod 3)) B_N').symm
      rw [← hmap]
      exact Matrix.det_eq_zero_of_row_eq_zero sys.i₀ fun j => by
        simp only [Matrix.map_apply, Int.coe_castRingHom]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (hrow0 j)
    rw [hBN'_det] at h3det
    have h37 : (3 : ℤ) ∣ 7 := Int.prime_three.dvd_of_dvd_pow h3det
    omega
  have hN := milgram_rank44_det9_pow7 G_N B_N (44 - sys.b) sys.i₀
    hG_N_symm hB_N_symm hG_N_even hB_N_even hG_N_pos hGN_BN hG_N_det hBN_i0
  have hb_eq : rankMod7 (M63 A) = sys.b := sys.hb_eq.symm
  rw [hb_eq]
  refine ⟨hL.2.2.1, hL.2.2.2, ?_⟩
  have h44sub : 2 ≤ 44 - sys.b := hN.2.2.2
  have hble : sys.b ≤ 44 := sys.hb_le
  omega

/-- **Double-Sided Milgram Theorem on `U = 1⊥`:**
    `rank_{F₇}((3I - A)|_U) ∈ {2, 4, …, 42}` (even, `≥ 2`, and `≤ 42`). -/
theorem full99_double_sided_milgram_on_U {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A) :
    Even (rankMod7OnU A) ∧ 2 ≤ rankMod7OnU A ∧ rankMod7OnU A ≤ 42 := by
  rw [← rankMod7_M63_eq_rankMod7OnU hA]
  exact full99_double_sided_milgram hA

end GlobalLattices

/-! ## Section 4. Rational Hasse–Witt Classification `W44` (`hasse p = w15c p`, `det = □`) -/

section RationalW44

private def Inv45 (s p : ZMod 8) (t : ZMod 4) : Prop :=
  s = 2 * (t.val : ZMod 8) + (if p = 5 ∨ p = 7 then 4 else 0) ∧
  ((p = 3 ∨ p = 7) ↔ t.val % 2 = 1) ∧ (p = 1 ∨ p = 3 ∨ p = 5 ∨ p = 7)

private instance (s p : ZMod 8) (t : ZMod 4) : Decidable (Inv45 s p t) := by
  unfold Inv45; infer_instance

private lemma inv45_step : ∀ r : ZMod 8, (r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) →
    ∀ (s p : ZMod 8) (t : ZMod 4), Inv45 s p t →
      Inv45 (r - 1 + s) (r * p) ((if r = 3 ∨ r = 7 then 1 else 0) + t) := by decide +kernel

private lemma odd_res45 {x : ℤ} (hx : Odd x) :
    ((x : ZMod 8) = 1 ∨ (x : ZMod 8) = 3 ∨ (x : ZMod 8) = 5 ∨ (x : ZMod 8) = 7) ∧
    (((x : ZMod 8) = 3 ∨ (x : ZMod 8) = 7) ↔ x % 4 = 3) := by
  obtain ⟨m, hm⟩ := hx
  have h8 : (x : ZMod 8) = ((x % 8 : ℤ) : ZMod 8) := (ZMod.intCast_mod x 8).symm
  have hr : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  have h4 : x % 4 = (x % 8) % 4 := by omega
  rw [h8, h4]
  rcases hr with h | h | h | h <;> rw [h] <;> decide

private lemma inv45_finset {n : ℕ} (d : Fin n → ℤ) (hd : ∀ i, Odd (d i)) (s : Finset (Fin n)) :
    Inv45 (∑ i ∈ s, ((d i : ZMod 8) - 1)) (∏ i ∈ s, (d i : ZMod 8))
      ((s.filter fun i => d i % 4 = 3).card : ZMod 4) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero]
    decide
  | insert a s ha ih =>
    have hr := odd_res45 (hd a)
    have hstep := inv45_step _ hr.1 _ _ _ ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.filter_insert]
    by_cases h : d a % 4 = 3
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp [ha]), Nat.cast_succ,
        add_comm _ (1 : ZMod 4)]
      rwa [if_pos (hr.2.mpr h)] at hstep
    · rw [if_neg h]
      rwa [if_neg (fun e => h (hr.2.mp e)), zero_add] at hstep

/-- 45 odd integers with `Σ ≡ 1 (mod 8)` and `∏ ≡ 1 (mod 8)` have `hasse2 = -1`. -/
private lemma hasse2_eq_neg_one_45 (d : Fin 45 → ℤ) (hd : ∀ i, Odd (d i))
    (hs : ((∑ i, d i : ℤ) : ZMod 8) = 1) (hp : ((∏ i, d i : ℤ) : ZMod 8) = 1) :
    hasse2 d = -1 := by
  have h := inv45_finset d hd Finset.univ
  rw [Finset.sum_sub_distrib, ← Int.cast_sum, hs, ← Int.cast_prod, hp] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  have key : ∀ t : ZMod 4, Inv45 (1 - (45 : ℕ) • 1) 1 t → t.val = 2 := by decide +kernel
  have ht := key _ h
  rw [ZMod.val_natCast] at ht
  rw [hasse2_eq_pow]
  apply Odd.neg_one_pow
  let c : ℕ := (Finset.univ.filter fun i => d i % 4 = 3).card
  have hc4 : c % 4 = 2 := ht
  obtain ⟨q, hq⟩ : ∃ q, c = 4 * q + 2 := ⟨c / 4, by omega⟩
  have hch : c.choose 2 = (2 * q + 1) * (4 * q + 1) := by
    rw [Nat.choose_two_right, hq, show 4 * q + 2 - 1 = 4 * q + 1 by omega,
      show (4 * q + 2) * (4 * q + 1) = 2 * ((2 * q + 1) * (4 * q + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  change Odd (c.choose 2)
  rw [hch]
  exact (odd_two_mul_add_one q).mul ⟨2 * q, by ring⟩

/-- Exact squareness of `G_L.det` for any `Full99LatticeSystem A`. -/
theorem full99_GL_det_isSquare {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A)
    (sys : Full99LatticeSystem A) :
    ∃ k : ℤ, sys.G_L.det = k ^ 2 := by
  have hmil := full99_double_sided_milgram hA
  have hbeven : Even sys.b := by rw [sys.hb_eq]; exact hmil.1
  obtain ⟨m, hm⟩ := hbeven
  refine ⟨3 * 7 ^ m, ?_⟩
  rw [sys.hG_L_det, hm, mul_pow, ← pow_mul, show m * 2 = m + m by omega]; norm_num

/-- `PosQ (toQ sys.G_L)`. -/
theorem full99_GL_posQ {A : Matrix99 Nat} (sys : Full99LatticeSystem A) :
    PosQ (toQ sys.G_L) := by
  intro v hv
  let D : ℕ := ∏ i : Fin 44, (v i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (v i).pos
  let w : Fin 44 → ℤ := fun i => (v i).num * ((D / (v i).den : ℕ) : ℤ)
  have hwQ : ∀ i : Fin 44, (w i : ℚ) = (D : ℚ) * v i := fun i => by
    have hdvd : (v i).den ∣ D := Finset.dvd_prod_of_mem (fun j : Fin 44 => (v j).den) (Finset.mem_univ i)
    have hdiv : ((D / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).pos.ne'
    calc (w i : ℚ) = ((v i).num : ℚ) * ((D / (v i).den : ℕ) : ℚ) := by push_cast [w]; rfl
      _ = ((v i).num : ℚ) / ((v i).den : ℚ) * (((D / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ)) := by
          field_simp [hden_ne]
      _ = v i * (D : ℚ) := by rw [Rat.num_div_den, hdiv]
      _ = (D : ℚ) * v i := mul_comm _ _
  have hw_ne : w ≠ 0 := fun h0 => hv (by
    ext i
    have hi : (D : ℚ) * v i = 0 := by rw [← hwQ i, h0]; simp
    exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne'))
  have hposZ : 0 < w ⬝ᵥ sys.G_L.mulVec w := sys.hG_L_pos w hw_ne
  have hquad : ((w ⬝ᵥ sys.G_L.mulVec w : ℤ) : ℚ) =
      (D : ℚ) ^ 2 * (v ⬝ᵥ (toQ sys.G_L).mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, toQ, Matrix.map_apply, Int.coe_castRingHom,
      Int.cast_sum, Int.cast_mul, hwQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  have hposQ : (0 : ℚ) < (D : ℚ) ^ 2 * (v ⬝ᵥ (toQ sys.G_L).mulVec v) := by
    rw [← hquad]; exact_mod_cast hposZ
  exact pos_of_mul_pos_right hposQ (sq_pos_of_pos (Nat.cast_pos.mpr hD_pos)).le

/-- Helper: `hasse p` of `diagonal e ⊥ ⟨1⟩` equals `hasse p` of `e`. -/
private lemma hasse_cons_right_one {n : ℕ} {p : ℕ} (hp : p.Prime) (e : Fin n → ℚ)
    (he : ∀ i, e i ≠ 0) (f : Fin (n + 1) → ℚ)
    (hc : IsCongr (fromBlocks (diagonal e) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℚ)) (diagonal f)) :
    hasse p hp f = hasse p hp e := by
  let g : Fin (n + 1) → ℚ := Fin.cons 1 e
  have hg0 : ∀ i, g i ≠ 0 := Fin.cases one_ne_zero he
  let σ : Fin n ⊕ Fin 1 ≃ Fin (n + 1) :=
    ((Equiv.sumComm (Fin n) (Fin 1)).trans (finSumFinEquiv (m := 1) (n := n))).trans
      (finCongr (Nat.add_comm 1 n))
  have hσ0 : σ.symm 0 = Sum.inr 0 := by
    apply σ.injective; rw [Equiv.apply_symm_apply]; rfl
  have hσs : ∀ j : Fin n, σ.symm j.succ = Sum.inl j := fun j => by
    apply σ.injective
    rw [Equiv.apply_symm_apply]
    ext
    simp [σ, finSumFinEquiv_apply_right]
  have hdiag : (fromBlocks (diagonal e) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℚ)).submatrix σ.symm σ.symm =
      diagonal g := by
    ext i j
    simp only [Matrix.submatrix_apply, diagonal_apply]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [hσ0, g]
    · simp [hσ0, hσs, (Fin.succ_ne_zero j').symm]
    · simp [hσ0, hσs, Fin.succ_ne_zero i']
    · simp [hσs, g, diagonal_apply]
  have hcg : IsCongr (diagonal g) (diagonal f) := by
    have h1 := isCongr_reindex (fromBlocks (diagonal e) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℚ)) σ.symm
    rw [hdiag] at h1
    exact h1.symm.trans hc
  rw [← hasse_congr_eq hp hg0 hcg]
  exact hasse_cons_one hp e he

/-- Helper: `hasse 2` of `toQ sys.G_L` is `-1` (via `G_L ⊥ ⟨1⟩` and `odd_unimodular_diagonalizes 45`). -/
private lemma full99_GL_hasse2 {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A)
    (sys : Full99LatticeSystem A) (e : Fin 44 → ℚ)
    (he : IsCongr (toQ sys.G_L) (diagonal e)) (he0 : ∀ i, e i ≠ 0) :
    hasse 2 Nat.prime_two e = -1 := by
  obtain ⟨kG, hkG⟩ := full99_GL_det_isSquare hA sys
  have hposQ := full99_GL_posQ sys
  let e45 : Fin 44 ⊕ Fin 1 ≃ Fin 45 := finSumFinEquiv (m := 44) (n := 1)
  let GL1_blk : Matrix (Fin 44 ⊕ Fin 1) (Fin 44 ⊕ Fin 1) ℤ := fromBlocks sys.G_L 0 0 1
  let GL1 : Matrix (Fin 45) (Fin 45) ℤ := GL1_blk.submatrix e45.symm e45.symm
  have hGL1_symm : GL1.IsSymm := by
    rw [Matrix.IsSymm, transpose_submatrix]; congr 1
    simp only [GL1_blk, fromBlocks_transpose, sys.hG_L_symm.eq, transpose_zero, transpose_one]
  have hGL1_det : GL1.det = sys.G_L.det := by
    rw [det_submatrix_equiv_self, det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hGL1_odd_det : Odd GL1.det := by
    rw [hGL1_det, sys.hG_L_det]
    exact (by decide : Odd (9 : ℤ)).mul ((by decide : Odd (7 : ℤ)).pow)
  have hGL1_odd_diag : (45 = 0 ∨ ∃ i : Fin 45, Odd (GL1 i i)) := by
    right; refine ⟨e45 (Sum.inr 0), ?_⟩
    simp only [GL1, Matrix.submatrix_apply, Equiv.symm_apply_apply, GL1_blk,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq]
    exact odd_one
  obtain ⟨T, d, hT_odd, hTAT, hd_odd⟩ :=
    odd_unimodular_diagonalizes 45 GL1 hGL1_symm hGL1_odd_det hGL1_odd_diag
  let i44 : Fin 45 := e45 (Sum.inr 0)
  let w : Fin 45 → ℤ := Pi.single i44 1
  have hw_char : ∀ x : Fin 45 → ℤ,
      ((x ⬝ᵥ GL1 *ᵥ x : ℤ) : ZMod 2) = ((w ⬝ᵥ GL1 *ᵥ x : ℤ) : ZMod 2) := by
    intro x
    have hx_quad : x ⬝ᵥ GL1 *ᵥ x =
        (fun i => x (e45 (Sum.inl i))) ⬝ᵥ sys.G_L *ᵥ (fun i => x (e45 (Sum.inl i))) +
          x i44 * x i44 := by
      simp only [dotProduct, Matrix.mulVec, GL1, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e45]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      have hL : ∀ i : Fin 44,
          ∑ j : Fin 45, GL1_blk (Sum.inl i) (e45.symm j) * x j =
            ∑ j : Fin 44, sys.G_L i j * x (e45 (Sum.inl j)) := fun i => by
        rw [← Equiv.sum_comp e45]; simp [GL1_blk, Fintype.sum_sum_type]
      have hR : ∑ j : Fin 45, GL1_blk (Sum.inr 0) (e45.symm j) * x j = x i44 := by
        rw [← Equiv.sum_comp e45]; simp [GL1_blk, i44, Fintype.sum_sum_type]
      simp_rw [hL, hR]; rfl
    have hwx : w ⬝ᵥ GL1 *ᵥ x = x i44 := by
      dsimp only [w]
      rw [single_dotProduct, one_mul]
      simp only [Matrix.mulVec, dotProduct, GL1, Matrix.submatrix_apply, i44, Equiv.symm_apply_apply]
      rw [← Equiv.sum_comp e45]; simp [GL1_blk, Fintype.sum_sum_type]
    rw [hx_quad, hwx]
    obtain ⟨t, ht⟩ := Matrix.quad_even_of_symm_diag_even sys.G_L sys.hG_L_symm sys.hG_L_even
      (fun i => x (e45 (Sum.inl i)))
    rw [ht]; push_cast
    exact (by decide : ∀ a b : ZMod 2, (a + a) + b * b = b) _ _
  have hsum_d : ((∑ i, d i : ℤ) : ZMod 8) = 1 := by
    have h1 := sum_diag_of_char GL1 T d w hT_odd hTAT hd_odd hw_char
    have hw1 : w ⬝ᵥ GL1 *ᵥ w = 1 := by simp [w, i44, GL1, GL1_blk, Matrix.mulVec_single]
    rw [hw1] at h1; simpa using h1
  have hprod_d : ((∏ i, d i : ℤ) : ZMod 8) = 1 := by
    have h1 := congrArg Matrix.det hTAT
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hGL1_det, hkG] at h1
    have hsq : ∏ i, d i = (T.det * kG) ^ 2 := by linarith
    have hkG_odd : Odd kG := by
      have hodd_sq : Odd (kG ^ 2) := by rw [← hkG, ← hGL1_det]; exact hGL1_odd_det
      rcases Int.even_or_odd kG with ⟨m, hm⟩ | ho
      · exfalso; rw [hm] at hodd_sq
        exact (Int.not_even_iff_odd.mpr hodd_sq) ⟨2 * m ^ 2, by ring⟩
      · exact ho
    rw [hsq, Int.cast_pow]; exact odd_sq_zmod8 (hT_odd.mul hkG_odd)
  have hh2_d : hasse2 d = -1 := hasse2_eq_neg_one_45 d hd_odd hsum_d hprod_d
  have hT0 : T.det ≠ 0 := fun h0 => by rw [h0] at hT_odd; exact (by decide : ¬ Odd (0 : ℤ)) hT_odd
  have hGL1_pos : PosQ (toQ GL1) := by
    have hblk_pos : PosQ (toQ GL1_blk) := fun v hv => by
      let vL : Fin 44 → ℚ := fun i => v (Sum.inl i)
      let vR : ℚ := v (Sum.inr 0)
      have hquad : v ⬝ᵥ (toQ GL1_blk).mulVec v = vL ⬝ᵥ (toQ sys.G_L).mulVec vL + vR * vR := by
        simp [dotProduct, Matrix.mulVec, toQ, GL1_blk, Fintype.sum_sum_type, vL, vR]
      rw [hquad]
      by_cases hL0 : vL = 0
      · have hRne : vR ≠ 0 := fun hR => hv (by
          ext x; rcases x with i | j
          · exact congrFun hL0 i
          · rw [Subsingleton.elim j 0]; exact hR)
        rw [hL0, Matrix.mulVec_zero, dotProduct_zero, zero_add]; exact mul_self_pos.mpr hRne
      · linarith [hposQ vL hL0, mul_self_nonneg vR]
    exact hblk_pos.congr (isCongr_reindex (toQ GL1_blk) e45.symm)
  have hd_pos : ∀ i, 0 < d i := fun i => by
    have hcol : (fun k => (T k i : ℚ)) ≠ 0 := fun h0 => hT0 (Matrix.det_eq_zero_of_column_eq_zero i
      fun k => by
        have hk : (T k i : ℚ) = 0 := congrFun h0 k
        exact_mod_cast hk)
    have h1 : (fun k => (T k i : ℚ)) ⬝ᵥ (toQ GL1).mulVec (fun k => (T k i : ℚ)) = (d i : ℚ) := by
      have hZ := congrFun (congrFun hTAT i) i
      rw [diagonal_apply_eq, Matrix.mul_assoc] at hZ
      have hQ := congrArg (Int.cast : ℤ → ℚ) hZ
      simpa [toQ, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec] using hQ
    exact_mod_cast (h1 ▸ hGL1_pos _ hcol)
  have hcongr_d : IsCongr (toQ GL1) (diagonal fun i => (d i : ℚ)) := by
    have hq : (toQ T)ᵀ * toQ GL1 * ((toQ T)ᵀ)ᵀ = diagonal fun i => (d i : ℚ) := by
      rw [Matrix.transpose_transpose, ← toQ_transpose, ← toQ_mul, ← toQ_mul, hTAT]
      ext i j; simp [toQ, diagonal_apply]
    refine isCongr_of_det (Equiv.refl _) _ _ _ hq ?_
    rw [det_diagonal, Finset.prod_ne_zero_iff]
    intro i _; exact_mod_cast (hd_pos i).ne'
  have hblk_to_e : IsCongr (toQ GL1_blk) (fromBlocks (diagonal e) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℚ)) := by
    obtain ⟨P, R, hPR, hRP, hP⟩ := he
    refine ⟨fromBlocks P 0 0 (1 : Matrix (Fin 1) (Fin 1) ℚ),
      fromBlocks R 0 0 (1 : Matrix (Fin 1) (Fin 1) ℚ), ?_, ?_, ?_⟩
    · simp [fromBlocks_multiply, hPR, fromBlocks_one]
    · simp [fromBlocks_multiply, hRP, fromBlocks_one]
    · have hGL1Q : toQ GL1_blk = fromBlocks (toQ sys.G_L) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
        ext x y; cases x <;> cases y <;> simp [toQ, GL1_blk, Matrix.one_apply]
      rw [hGL1Q]; simp [fromBlocks_transpose, fromBlocks_multiply, hP]
  have hcongr_ed : IsCongr (fromBlocks (diagonal e) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℚ))
      (diagonal fun i => (d i : ℚ)) :=
    hblk_to_e.symm.trans ((isCongr_reindex (toQ GL1_blk) e45.symm).trans hcongr_d)
  rw [← hasse_cons_right_one Nat.prime_two e he0 (fun i => (d i : ℚ)) hcongr_ed,
    hasse_two_eq_hasse2 d hd_odd, hh2_d]

/-- Helper: `hasse 3` of `toQ sys.G_L` is `1` (via the 9-glue overlattice `U2 = [U | v₀]`, `G2.det = 11 * 7^b`). -/
private lemma full99_GL_hasse3 {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A)
    (sys : Full99LatticeSystem A) (e : Fin 44 → ℚ)
    (he : IsCongr (toQ sys.G_L) (diagonal e)) (he0 : ∀ i, e i ≠ 0) :
    hasse 3 (by decide) e = 1 := by
  obtain ⟨kG, hkG⟩ := full99_GL_det_isSquare hA sys
  let v₀ : Fin 99 → ℤ := ((3 : ℤ) • (1 : Matrix (Fin 99) (Fin 99) ℤ) - AZ A).mulVec (Pi.single 0 1)
  let w₀ : Fin 44 → ℤ := (sys.W * sys.Uᵀ).mulVec (Pi.single 0 1)
  have hglue : sys.U.mulVec w₀ - (fun _ : Fin 99 => (1 : ℤ)) = (9 : ℤ) • v₀ := by
    have hMUw : sys.U.mulVec w₀ = (M63 A).mulVec (Pi.single 0 1) := by
      dsimp only [w₀]; rw [mulVec_mulVec, ← Matrix.mul_assoc, ← sys.hM_eq]
    rw [hMUw]
    ext i
    simp only [M63, v₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one,
      Matrix.col_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      J99, Matrix.of_apply]
    ring
  let U1 : Matrix (Fin 99) (Fin 44 ⊕ Fin 1) ℤ :=
    Matrix.of fun a x => Sum.elim (fun j => sys.U a j) (fun _ => 1) x
  let U2 : Matrix (Fin 99) (Fin 44 ⊕ Fin 1) ℤ :=
    Matrix.of fun a x => Sum.elim (fun j => sys.U a j) (fun _ => v₀ a) x
  let G1 : Matrix (Fin 44 ⊕ Fin 1) (Fin 44 ⊕ Fin 1) ℤ := U1ᵀ * U1
  let G2 : Matrix (Fin 44 ⊕ Fin 1) (Fin 44 ⊕ Fin 1) ℤ := U2ᵀ * U2
  have hU_sum0 : ∀ j : Fin 44, ∑ a : Fin 99, sys.U a j = 0 := fun j => by
    have hJU : J99 * sys.U = 0 := by
      have h63 : (63 : ℤ) • (J99 * sys.U) = 0 := by
        calc (63 : ℤ) • (J99 * sys.U) = J99 * ((63 : ℤ) • sys.U) := by rw [Matrix.mul_smul]
          _ = J99 * (M63 A * sys.U) := by rw [sys.hMU]
          _ = (J99 * M63 A) * sys.U := (Matrix.mul_assoc _ _ _).symm
          _ = 0 := by rw [J99_mul_M63 hA, Matrix.zero_mul]
      ext a b
      have h := congrFun (congrFun h63 a) b
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left (by decide)
    simpa [Matrix.mul_apply, J99] using congrFun (congrFun hJU 0) j
  have hG1_blk : G1 = fromBlocks sys.G_L 0 0 (Matrix.of fun _ _ => (99 : ℤ)) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp [G1, U1, sys.hG_L_eq, Matrix.mul_apply]
    · simp [G1, U1, Matrix.mul_apply, hU_sum0 i]
    · simp [G1, U1, Matrix.mul_apply, hU_sum0 j]
    · simp [G1, U1, Matrix.mul_apply]
  let Q_mat : Matrix (Fin 44 ⊕ Fin 1) (Fin 44 ⊕ Fin 1) ℚ :=
    fromBlocks 1 (Matrix.of fun i _ => (w₀ i : ℚ) / 9) 0 (Matrix.of fun _ _ => -(1 : ℚ) / 9)
  have hU2_eq : toQ U2 = toQ U1 * Q_mat := by
    ext a y
    rcases y with j | j
    · simp [toQ, U2, U1, Q_mat, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · have hga := congrFun hglue a
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hga
      have hgaQ : (∑ i : Fin 44, (sys.U a i : ℚ) * (w₀ i : ℚ)) - 1 = 9 * (v₀ a : ℚ) := by
        exact_mod_cast hga
      simp only [toQ, U2, U1, Q_mat, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr,
        Int.coe_castRingHom, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₂,
        fromBlocks_apply₂₂, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Sum.elim_inl, Int.cast_one]
      have hsum : ∑ i : Fin 44, (sys.U a i : ℚ) * ((w₀ i : ℚ) / 9) =
          (∑ i : Fin 44, (sys.U a i : ℚ) * (w₀ i : ℚ)) / 9 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]; linarith
  have hG2_eq : Q_matᵀ * toQ G1 * Q_mat = toQ G2 := by
    have hG1Q : toQ G1 = (toQ U1)ᵀ * toQ U1 := by rw [← toQ_transpose, ← toQ_mul]
    have hG2Q : toQ G2 = (toQ U2)ᵀ * toQ U2 := by rw [← toQ_transpose, ← toQ_mul]
    rw [hG2Q, hU2_eq, Matrix.transpose_mul, hG1Q]; simp only [Matrix.mul_assoc]
  have hQdet : Q_mat.det = -(1 : ℚ) / 9 := by
    rw [det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, det_fin_one]; rfl
  have hG2_det : G2.det = 11 * 7 ^ sys.b := by
    have h1 := congrArg Matrix.det hG2_eq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQdet, toQ_det, toQ_det] at h1
    have hG1_det : G1.det = 99 * (9 * 7 ^ sys.b) := by
      rw [hG1_blk, det_fromBlocks_zero₁₂, det_fin_one, sys.hG_L_det]; simp [mul_comm]
    rw [hG1_det] at h1
    have hZ : (G2.det : ℚ) = ((11 * 7 ^ sys.b : ℤ) : ℚ) := by rw [← h1]; push_cast; ring
    exact_mod_cast hZ
  let e45 : Fin 44 ⊕ Fin 1 ≃ Fin 45 := finSumFinEquiv (m := 44) (n := 1)
  let G2f : Matrix (Fin 45) (Fin 45) ℤ := G2.submatrix e45.symm e45.symm
  have hG2f_symm : G2f.IsSymm := by
    rw [Matrix.IsSymm, transpose_submatrix]; congr 1; simp [G2, Matrix.transpose_mul]
  have h3ndvd : ¬ ((3 : ℤ) ∣ G2f.det) := by
    rw [det_submatrix_equiv_self, hG2_det]
    intro h3
    rcases Int.prime_three.dvd_or_dvd h3 with h | h
    · omega
    · have : (3 : ℤ) ∣ 7 := Int.prime_three.dvd_of_dvd_pow h; omega
  let f99 : Fin 45 → ℚ := Fin.cons 99 e
  have hcongr_G2f : IsCongr (toQ G2f) (diagonal f99) := by
    have h1 : IsCongr (toQ G2f) (toQ G2) := (isCongr_reindex (toQ G2) e45.symm).symm
    have h2 : IsCongr (toQ G2) (toQ G1) := by
      refine (isCongr_of_det (Equiv.refl _) (toQ G1) (toQ G2) Q_matᵀ ?_ ?_).symm
      · simpa [Matrix.transpose_transpose] using hG2_eq
      · rw [toQ_det, hG2_det]; positivity
    have h3 : IsCongr (toQ G1)
        (fromBlocks (diagonal e) 0 0 (Matrix.of fun (_ _ : Fin 1) => (99 : ℚ))) := by
      obtain ⟨P, R, hPR, hRP, hP⟩ := he
      refine ⟨fromBlocks P 0 0 (1 : Matrix (Fin 1) (Fin 1) ℚ),
        fromBlocks R 0 0 (1 : Matrix (Fin 1) (Fin 1) ℚ), ?_, ?_, ?_⟩
      · simp [fromBlocks_multiply, hPR, fromBlocks_one]
      · simp [fromBlocks_multiply, hRP, fromBlocks_one]
      · have hG1Q : toQ G1 =
            fromBlocks (toQ sys.G_L) 0 0 (Matrix.of fun (_ _ : Fin 1) => (99 : ℚ)) := by
          rw [hG1_blk]; ext x y; cases x <;> cases y <;> simp [toQ]
        rw [hG1Q]; simp [fromBlocks_transpose, fromBlocks_multiply, hP]
    let σ : Fin 44 ⊕ Fin 1 ≃ Fin 45 :=
      (Equiv.sumComm (Fin 44) (Fin 1)).trans (finSumFinEquiv (m := 1) (n := 44))
    have hσ0 : σ.symm 0 = Sum.inr 0 := rfl
    have hσs : ∀ j : Fin 44, σ.symm j.succ = Sum.inl j := fun j => by
      change Equiv.sumComm (Fin 1) (Fin 44) ((finSumFinEquiv (m := 1) (n := 44)).symm j.succ) = Sum.inl j
      have : (finSumFinEquiv (m := 1) (n := 44)).symm j.succ = Sum.inr j := by
        apply (finSumFinEquiv (m := 1) (n := 44)).injective
        rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
        ext; dsimp; omega
      rw [this]; rfl
    have h4 : IsCongr (fromBlocks (diagonal e) 0 0 (Matrix.of fun (_ _ : Fin 1) => (99 : ℚ)))
        (diagonal f99) := by
      have hre := isCongr_reindex
        (fromBlocks (diagonal e) 0 0 (Matrix.of fun (_ _ : Fin 1) => (99 : ℚ))) σ.symm
      have hdiag : (fromBlocks (diagonal e) 0 0 (Matrix.of fun (_ _ : Fin 1) => (99 : ℚ))).submatrix
          σ.symm σ.symm = diagonal f99 := by
        ext i j
        simp only [Matrix.submatrix_apply, diagonal_apply]
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [hσ0, f99]
        · simp [hσ0, hσs, (Fin.succ_ne_zero j').symm]
        · simp [hσ0, hσs, Fin.succ_ne_zero i']
        · simp [hσs, f99, diagonal_apply]
      rwa [hdiag] at hre
    exact h1.trans (h2.trans (h3.trans h4))
  have h3_f99 : hasse 3 (by decide) f99 = 1 :=
    hasse_eq_one_of_not_dvd_det (by decide) (by decide) G2f hG2f_symm h3ndvd hcongr_G2f
  have hf99_0 : ∀ i : Fin 45, f99 i ≠ 0 := fun i =>
    Fin.cases (by simp [f99]) he0 i
  rw [hasse_cons (by decide) f99 hf99_0] at h3_f99
  have hprod_sq : ∃ r : ℚ, r ≠ 0 ∧ ∏ i, e i = r ^ 2 := by
    obtain ⟨P, R, hPR, _, hP⟩ := he
    have hdet := congrArg Matrix.det hP
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, toQ_det, hkG] at hdet
    have hP0 : P.det ≠ 0 := fun h0 => by
      have := congrArg Matrix.det hPR
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
    have hk0 : (kG : ℚ) ≠ 0 := fun h0 => by
      have hG0 : sys.G_L.det = 0 := by rw [hkG, show kG = 0 by exact_mod_cast h0]; ring
      exact (Matrix.det_pos_of_symm_pos sys.G_L sys.hG_L_symm sys.hG_L_pos).ne' hG0
    refine ⟨P.det * (kG : ℚ), mul_ne_zero hP0 hk0, ?_⟩
    rw [← hdet]; push_cast; ring
  obtain ⟨r, hr0, hr_eq⟩ := hprod_sq
  have htail : (fun i : Fin 44 => f99 i.succ) = e := by ext i; rfl
  have hhead : f99 0 = 99 := rfl
  rw [hhead, htail, hr_eq] at h3_f99
  have h99sq : hilbertSym 3 (by decide) 99 (r ^ 2) = 1 := by
    rw [show r ^ 2 = 1 * r ^ 2 by ring,
      hilbertSym_mul_sq_right (by decide) (by norm_num) one_ne_zero hr0,
      hilbertSym_one_right (by decide) (by norm_num)]
  rw [h99sq, one_mul] at h3_f99
  exact h3_f99

/-- **Main Theorem (`W44` Rational Hasse–Witt Classification of `L_{-4}`):**
    For ANY `A : Matrix99 Nat` satisfying `Matrix99.ConwayAdj A` and its saturated rank-44
    eigenlattice `sys.G_L`, every rational diagonalization `e : Fin 44 → ℚ` of `toQ sys.G_L`
    satisfies:
    - `∀ i, 0 < e i` (positive definite),
    - `IsSquare (sys.G_L.det : ℚ)` (exact square determinant),
    - `∀ p, p.Prime → hasse p hp e = w15c p` (`-1` at `p = 2, 7`, `+1` at all other primes). -/
theorem full99_eigenlattice_w44 {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A)
    (sys : Full99LatticeSystem A) (e : Fin 44 → ℚ)
    (he : IsCongr (toQ sys.G_L) (diagonal e)) :
    (∀ i, 0 < e i) ∧
    IsSquare (sys.G_L.det : ℚ) ∧
    ∀ (p : ℕ) (hp : p.Prime), hasse p hp e = w15c p := by
  obtain ⟨kG, hkG⟩ := full99_GL_det_isSquare hA sys
  have hposQ : PosQ (toQ sys.G_L) := full99_GL_posQ sys
  have he_pos : ∀ i, 0 < e i := fun i => by
    have := hposQ.congr he (Pi.single i 1) (by simp)
    rwa [single_one_dotProduct, mulVec_diagonal, Pi.single_eq_same, mul_one] at this
  have he0 : ∀ i, e i ≠ 0 := fun i => (he_pos i).ne'
  have hsqQ : IsSquare (sys.G_L.det : ℚ) := ⟨(kG : ℚ), by rw [hkG]; push_cast; ring⟩
  refine ⟨he_pos, hsqQ, fun p hp => ?_⟩
  have htwo := full99_GL_hasse2 hA sys e he he0
  have hthree := full99_GL_hasse3 hA sys e he he0
  have hother : ∀ (q : ℕ) (hq : q.Prime), q ≠ 2 → q ≠ 3 → q ≠ 7 → hasse q hq e = 1 := by
    intro q hq h2 h3 h7
    refine hasse_eq_one_of_not_dvd_det hq h2 sys.G_L sys.hG_L_symm (fun hdv => ?_) he
    rw [sys.hG_L_det] at hdv
    have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hqp.dvd_or_dvd hdv with hq9 | hq7
    · rw [show (9 : ℤ) = 3 ^ 2 by norm_num] at hq9
      have hq3 : (q : ℤ) ∣ 3 := hqp.dvd_of_dvd_pow hq9
      exact h3 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (by exact_mod_cast hq3))
    · have hq7' : (q : ℤ) ∣ 7 := hqp.dvd_of_dvd_pow hq7
      exact h7 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (by exact_mod_cast hq7'))
  unfold w15c
  by_cases h2 : p = 2
  · subst h2; rw [if_pos (Or.inl rfl)]; exact htwo
  by_cases h3 : p = 3
  · subst h3; rw [if_neg (by decide)]; exact hthree
  by_cases h7 : p = 7
  swap
  · rw [if_neg (not_or.mpr ⟨h2, h7⟩)]; exact hother p hp h2 h3 h7
  subst h7
  rw [if_pos (Or.inr rfl)]
  let T : Finset ℕ :=
    insert 2 (insert 3 (insert 7 (∏ i : Fin 44, (intRep (e i)).natAbs).primeFactors))
  have h2T : 2 ∈ T := Finset.mem_insert_self _ _
  have h7T : 7 ∈ T.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
  have hrec : ∏ q ∈ T, hasseN q e = 1 := by
    refine hasse_reciprocity_pos T h2T e he_pos fun i q hq hdv => ?_
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Nat.mem_primeFactors.mpr ⟨hq, ?_, ?_⟩)))
    · exact (Int.natCast_dvd.mp hdv).trans
        (Finset.dvd_prod_of_mem (fun j : Fin 44 => (intRep (e j)).natAbs) (Finset.mem_univ i))
    · exact Finset.prod_ne_zero_iff.mpr fun j _ =>
        Int.natAbs_ne_zero.mpr (by
          simp only [intRep, mul_ne_zero_iff]
          exact ⟨Rat.num_ne_zero.mpr (he_pos j).ne', Nat.cast_ne_zero.mpr (e j).pos.ne'⟩)
  have hrest : ∏ q ∈ (T.erase 2).erase 7, hasseN q e = 1 := by
    refine Finset.prod_eq_one fun q hq => ?_
    simp only [Finset.mem_erase] at hq
    obtain ⟨q7, q2, hqT⟩ := hq
    by_cases q3 : q = 3
    · subst q3; rw [hasseN_prime (by decide)]; exact hthree
    · have qp : q.Prime := by
        rcases Finset.mem_insert.mp hqT with h | h
        · exact absurd h q2
        rcases Finset.mem_insert.mp h with h | h
        · exact absurd h q3
        rcases Finset.mem_insert.mp h with h | h
        · exact absurd h q7
        exact Nat.prime_of_mem_primeFactors h
      rw [hasseN_prime qp]; exact hother q qp q2 q3 q7
  rw [← Finset.mul_prod_erase T _ h2T, ← Finset.mul_prod_erase (T.erase 2) _ h7T, hrest, mul_one,
    hasseN_prime Nat.prime_two, htwo, hasseN_prime hp] at hrec
  omega

/-- The model diagonal form `I_{42} ⊥ ⟨7, 7⟩` (positive definite, square det `49`, `hasse p = w15c p`). -/
def modelW44Diag : Fin 44 → ℚ :=
  fun i => if i.val < 42 then 1 else 7

/-- Exact rational invariants of `I_{42} ⊥ ⟨7, 7⟩`: positive definite, determinant `49 = 7²`,
    and `hasse p = w15c p` for every prime `p` (matching `full99_eigenlattice_w44` at every place). -/
theorem modelW44_invariants :
    (∀ i, 0 < modelW44Diag i) ∧
    (∏ i, modelW44Diag i = 49) ∧
    ∀ (p : ℕ) (hp : p.Prime), hasse p hp modelW44Diag = w15c p := by
  have hpos : ∀ i, 0 < modelW44Diag i := fun i => by unfold modelW44Diag; split_ifs <;> norm_num
  have hprod : ∏ i, modelW44Diag i = 49 := by
    have hsplit : (Finset.univ : Finset (Fin 44)) =
        (Finset.univ.filter fun i : Fin 44 => i.val < 42) ∪
          (Finset.univ.filter fun i : Fin 44 => ¬ i.val < 42) := by
      ext i; simp; exact lt_or_ge i.val 42
    rw [hsplit, Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin 44 => i.val < 42), modelW44Diag i = 1 :=
      Finset.prod_eq_one fun i hi => by simp only [modelW44Diag, (Finset.mem_filter.mp hi).2, ↓reduceIte]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin 44 => ¬ i.val < 42), modelW44Diag i = 49 := by
      have hcard : (Finset.univ.filter (fun i : Fin 44 => ¬ i.val < 42)).card = 2 := by decide
      have hval : ∀ i ∈ Finset.univ.filter (fun i : Fin 44 => ¬ i.val < 42), modelW44Diag i = 7 :=
        fun i hi => by simp only [modelW44Diag, (Finset.mem_filter.mp hi).2, ↓reduceIte]
      rw [Finset.prod_congr rfl hval, Finset.prod_const, hcard]; norm_num
    rw [h1, h2, one_mul]
  refine ⟨hpos, hprod, fun p hp => ?_⟩
  have hpair : hasse p hp modelW44Diag = hilbertSym p hp 7 7 := by
    unfold hasse
    have hterm : ∀ i : Fin 44, ∀ j ∈ Finset.Ioi i,
        hilbertSym p hp (modelW44Diag i) (modelW44Diag j) =
          if i = ⟨42, by omega⟩ ∧ j = ⟨43, by omega⟩ then hilbertSym p hp 7 7 else 1 := by
      intro i j hj
      have hij : i < j := Finset.mem_Ioi.mp hj
      by_cases hi : i.val < 42
      · have hne : ¬ (i = ⟨42, by omega⟩ ∧ j = ⟨43, by omega⟩) := by
          rintro ⟨hi42, _⟩
          have hv := congrArg Fin.val hi42; dsimp at hv; omega
        rw [if_neg hne]; simp only [modelW44Diag, hi, ↓reduceIte]
        exact hilbertSym_one_left hp (hpos j).ne'
      · have hi_lt := i.isLt; have hj_lt := j.isLt; have hij_val : i.val < j.val := hij
        have hi42 : i = ⟨42, by omega⟩ := Fin.ext (by dsimp; omega)
        have hj43 : j = ⟨43, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [if_pos ⟨hi42, hj43⟩, hi42, hj43]; simp [modelW44Diag]
    rw [Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl (hterm i)]
    rw [Finset.prod_eq_single (⟨42, by omega⟩ : Fin 44)]
    · rw [Finset.prod_eq_single (⟨43, by omega⟩ : Fin 44)]
      · simp
      · intro j _ hj; exact if_neg (fun h => hj h.2)
      · intro h; exact absurd (Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (by decide : 42 < 43))) h
    · intro i _ hi
      exact Finset.prod_eq_one fun j _ => if_neg (fun h => hi h.1)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpair]
  have hh2 : ∀ (q : ℕ) (hq : q.Prime), hasse q hq (fun _ : Fin 2 => (7 : ℚ)) = hilbertSym q hq 7 7 := by
    intro q hq
    unfold hasse; rw [Fin.prod_univ_two]
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]
  unfold w15c
  by_cases h2 : p = 2
  · subst h2; rw [if_pos (Or.inl rfl)]
    simpa [hil2] using ConwayLattice.HilbertWitt.hilbertSym_two_eq_hil2 (u := 7) (v := 7) (by decide) (by decide)
  by_cases h7 : p = 7
  · subst h7; rw [if_pos (Or.inr rfl)]
    let T : Finset ℕ := {2, 7}
    have h2T : 2 ∈ T := by decide
    have hrec : ∏ q ∈ T, hasseN q (fun _ : Fin 2 => (7 : ℚ)) = 1 := by
      refine hasse_reciprocity_pos T h2T (fun _ : Fin 2 => (7 : ℚ)) (fun _ => by norm_num) ?_
      intro _ q hq hd
      have hq7 : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp
        (by exact_mod_cast (by simpa [intRep] using hd : (q : ℤ) ∣ 7))
      subst hq7; decide
    have hT : T = {2, 7} := rfl
    rw [hT, Finset.prod_pair (by decide : 2 ≠ 7),
      hasseN_prime Nat.prime_two, hasseN_prime hp, hh2 2 Nat.prime_two, hh2 7 hp] at hrec
    have h2val : hilbertSym 2 Nat.prime_two 7 7 = -1 := by
      simpa [hil2] using ConwayLattice.HilbertWitt.hilbertSym_two_eq_hil2 (u := 7) (v := 7) (by decide) (by decide)
    rw [h2val] at hrec; omega
  · rw [if_neg (not_or.mpr ⟨h2, h7⟩)]
    have hnot : ¬ ((p : ℤ) ∣ 7) := fun hd =>
      h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast hd))
    have hd : hasse p hp (fun _ : Fin 2 => (7 : ℚ)) = 1 := by
      refine hasse_eq_one_of_not_dvd_det hp h2 (diagonal fun _ : Fin 2 => (7 : ℤ))
        (by simp [Matrix.IsSymm]) ?_ ?_
      · rw [det_diagonal]; simp only [Fin.prod_univ_two]
        intro hd
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h <;> exact hnot h
      · refine ⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1, ?_⟩
        ext i j; simp [toQ, diagonal_apply, Matrix.one_apply]
    rw [← hh2 p hp, hd]

/-- Scaling a 44-dimensional form with square determinant by `63 = 3² · 7` preserves `hasse p`. -/
private lemma hasse_scale63_dim44 {p : ℕ} (hp : p.Prime) (e : Fin 44 → ℚ)
    (he0 : ∀ i, e i ≠ 0) (hsq : ∃ r : ℚ, r ≠ 0 ∧ ∏ i, e i = r ^ 2) :
    hasse p hp (fun i => 63 * e i) = hasse p hp e := by
  have hpair : ∀ i j : Fin 44,
      hilbertSym p hp (63 * e i) (63 * e j) =
        hilbertSym p hp 7 7 * hilbertSym p hp 7 (e j) *
          hilbertSym p hp (e i) 7 * hilbertSym p hp (e i) (e j) := fun i j => by
    rw [show 63 * e i = (7 * e i) * 3 ^ 2 by ring,
      show 63 * e j = (7 * e j) * 3 ^ 2 by ring,
      hilbertSym_mul_sq_left hp (mul_ne_zero (by norm_num) (he0 i))
        (mul_ne_zero (mul_ne_zero (by norm_num) (he0 j)) (by norm_num)) (by norm_num),
      hilbertSym_mul_sq_right hp (mul_ne_zero (by norm_num) (he0 i))
        (mul_ne_zero (by norm_num) (he0 j)) (by norm_num),
      hilbertSym_mul_left hp (by norm_num : (7 : ℚ) ≠ 0) (he0 i) (mul_ne_zero (by norm_num) (he0 j)),
      hilbertSym_mul_right (c := (7 : ℚ)) (a := (7 : ℚ)) (b := e j) hp
        (by norm_num) (he0 j) (by norm_num),
      hilbertSym_mul_right (c := e i) (a := (7 : ℚ)) (b := e j) hp
        (by norm_num) (he0 j) (he0 i)]
    ring
  unfold hasse
  simp_rw [hpair]
  have hsplit4 :
      ∏ i : Fin 44, ∏ j ∈ Finset.Ioi i,
        (hilbertSym p hp 7 7 * hilbertSym p hp 7 (e j) *
          hilbertSym p hp (e i) 7 * hilbertSym p hp (e i) (e j)) =
      (∏ i : Fin 44, ∏ _j ∈ Finset.Ioi i, hilbertSym p hp 7 7) *
      (∏ i : Fin 44, ∏ j ∈ Finset.Ioi i, (hilbertSym p hp 7 (e j) * hilbertSym p hp (e i) 7)) *
      (∏ i : Fin 44, ∏ j ∈ Finset.Ioi i, hilbertSym p hp (e i) (e j)) := by
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
  rw [hsplit4]
  have hfac1 : ∏ i : Fin 44, ∏ _j ∈ Finset.Ioi i, hilbertSym p hp 7 7 = 1 := by
    simp only [Finset.prod_const]
    rw [Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ i : Fin 44, (Finset.Ioi i).card = 946 := by decide
    rw [hsum, show (946 : ℕ) = 2 * 473 by norm_num, pow_mul, sq,
      hilbertSym_mul_self_eq_one hp (by norm_num) (by norm_num), one_pow]
  have hfac2 : ∏ i : Fin 44, ∏ j ∈ Finset.Ioi i,
      (hilbertSym p hp 7 (e j) * hilbertSym p hp (e i) 7) = 1 := by
    have hcomm : ∀ i j : Fin 44,
        hilbertSym p hp 7 (e j) * hilbertSym p hp (e i) 7 =
          hilbertSym p hp 7 (e i) * hilbertSym p hp 7 (e j) := fun i j => by
      rw [hilbertSym_symm hp (e i) 7, mul_comm]
    simp_rw [hcomm]
    have hcount : ∏ i : Fin 44, ∏ j ∈ Finset.Ioi i,
          (hilbertSym p hp 7 (e i) * hilbertSym p hp 7 (e j)) =
        ∏ k : Fin 44, (hilbertSym p hp 7 (e k)) ^ 43 := by
      have hL : ∏ i : Fin 44, ∏ j ∈ Finset.Ioi i,
            (hilbertSym p hp 7 (e i) * hilbertSym p hp 7 (e j)) =
          (∏ i : Fin 44, (hilbertSym p hp 7 (e i)) ^ (Finset.Ioi i).card) *
          (∏ i : Fin 44, ∏ j ∈ Finset.Ioi i, hilbertSym p hp 7 (e j)) := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const]
      have hR : ∏ i : Fin 44, ∏ j ∈ Finset.Ioi i, hilbertSym p hp 7 (e j) =
          ∏ j : Fin 44, (hilbertSym p hp 7 (e j)) ^ (Finset.Iio j).card := by
        have hswap : ∏ i : Fin 44, ∏ j ∈ Finset.Ioi i, hilbertSym p hp 7 (e j) =
            ∏ j : Fin 44, ∏ i ∈ Finset.Iio j, hilbertSym p hp 7 (e j) := by
          rw [Finset.prod_sigma', Finset.prod_sigma']
          refine Finset.prod_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
          · intro ⟨i, j⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
              true_and] at hx ⊢; exact hx
          · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
            exact Sigma.ext h.2 (heq_of_eq h.1)
          · intro ⟨j, i⟩ hy
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hy
            exact ⟨⟨i, j⟩, by simp [hy], rfl⟩
          · intro ⟨i, j⟩ _; rfl
        rw [hswap]; exact Finset.prod_congr rfl fun j _ => Finset.prod_const _
      rw [hL, hR, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← pow_add]; congr 1
      have hun : Finset.Ioi k ∪ Finset.Iio k = Finset.univ.erase k := by
        ext x
        simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => lt_or_gt_of_ne h.symm⟩
      have hdisj : Disjoint (Finset.Ioi k) (Finset.Iio k) :=
        Finset.disjoint_left.mpr fun x hx hy => lt_asymm (Finset.mem_Ioi.mp hx) (Finset.mem_Iio.mp hy)
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin]
    rw [hcount, Finset.prod_pow]
    have hprod_mul : ∏ k : Fin 44, hilbertSym p hp 7 (e k) = hilbertSym p hp 7 (∏ k : Fin 44, e k) := by
      have aux : ∀ s : Finset (Fin 44),
          ∏ k ∈ s, hilbertSym p hp 7 (e k) = hilbertSym p hp 7 (∏ k ∈ s, e k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [hilbertSym_one_right hp (by norm_num : (7 : ℚ) ≠ 0)]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
          exact (hilbertSym_mul_right (c := (7 : ℚ)) (a := e a) (b := ∏ k ∈ s, e k) hp
            (he0 a) (Finset.prod_ne_zero_iff.mpr fun k _ => he0 k) (by norm_num)).symm
      exact aux Finset.univ
    rw [hprod_mul]
    obtain ⟨r, hr0, hr_eq⟩ := hsq
    rw [hr_eq, show r ^ 2 = 1 * r ^ 2 by ring,
      hilbertSym_mul_sq_right hp (by norm_num : (7 : ℚ) ≠ 0) one_ne_zero hr0,
      hilbertSym_one_right hp (by norm_num : (7 : ℚ) ≠ 0), one_pow]
  rw [hfac1, hfac2, one_mul, one_mul]

/-- Helper: rational congruence `(63 : ℚ) • toQ sys.G_L ≅_ℚ toQ ((M63 A).submatrix P P)`. -/
private lemma congr_63GL_pivot44 {A : Matrix99 Nat} (sys : Full99LatticeSystem A)
    (P : Fin 44 → Fin 99) (hD : ((M63 A).submatrix P P).det ≠ 0) :
    IsCongr ((63 : ℚ) • toQ sys.G_L) (toQ ((M63 A).submatrix P P)) := by
  have hsub : (M63 A).submatrix P P = (sys.U.submatrix P id) * sys.W * (sys.U.submatrix P id)ᵀ := by
    rw [sys.hM_eq]; ext i j
    simp [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hUP_det : (toQ ((M63 A).submatrix P P)).det ≠ 0 := by rw [toQ_det]; exact_mod_cast hD
  have hc_W_P : IsCongr (toQ sys.W) (toQ ((M63 A).submatrix P P)) := by
    refine isCongr_of_det (Equiv.refl _) (toQ sys.W) (toQ ((M63 A).submatrix P P))
      (toQ (sys.U.submatrix P id)) ?_ hUP_det
    rw [← toQ_transpose, ← toQ_mul, ← toQ_mul, ← hsub]
  have hc_GL_W : IsCongr ((63 : ℚ) • toQ sys.G_L) (toQ sys.W) := by
    have hW_detQ : (toQ sys.W).det ≠ 0 := by rw [toQ_det, sys.hW_det]; positivity
    refine isCongr_of_det (Equiv.refl _) ((63 : ℚ) • toQ sys.G_L) (toQ sys.W)
      ((63 : ℚ)⁻¹ • toQ sys.W) ?_ hW_detQ
    have hWGQ : toQ sys.W * toQ sys.G_L = (63 : ℚ) • 1 := by
      rw [← toQ_mul, sys.hWG_L, toQ_smul, toQ_one]; norm_num
    have hWsymQ : (toQ sys.W)ᵀ = toQ sys.W := by rw [← toQ_transpose, sys.hW_symm.eq]
    simp only [Matrix.transpose_smul, hWsymQ, Matrix.smul_mul, Matrix.mul_smul, hWGQ,
      Matrix.one_mul, smul_smul]
    norm_num
  exact hc_GL_W.trans hc_W_P

/-- **Corank-0 Determinant Squareness on `M63 A`:**
    For ANY `Matrix99.ConwayAdj A` and ANY `44`-tuple `P : Fin 44 → Fin 99`,
    `det((M63 A).submatrix P P)` is an exact integer square. -/
theorem full99_pivot44_det_isSquare {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A)
    (P : Fin 44 → Fin 99) :
    ∃ k : ℤ, ((M63 A).submatrix P P).det = k ^ 2 := by
  let sys := mkFull99LatticeSystem hA
  have hmil := full99_double_sided_milgram hA
  have hbeven : Even sys.b := by rw [sys.hb_eq]; exact hmil.1
  obtain ⟨m, hm⟩ := hbeven
  have hsub : (M63 A).submatrix P P = (sys.U.submatrix P id) * sys.W * (sys.U.submatrix P id)ᵀ := by
    rw [sys.hM_eq]; ext i j
    simp [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hdet : ((M63 A).submatrix P P).det = sys.W.det * ((sys.U.submatrix P id).det) ^ 2 := by
    rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have h44sub : 44 - sys.b = 2 * (22 - m) := by have := sys.hb_le; omega
  refine ⟨3 ^ 43 * 7 ^ (22 - m) * (sys.U.submatrix P id).det, ?_⟩
  rw [hdet, sys.hW_det, h44sub]
  have h9 : (9 : ℤ) ^ 43 = (3 ^ 43) ^ 2 := by rw [← pow_mul, mul_comm 43 2, pow_mul]; norm_num
  have h7 : (7 : ℤ) ^ (2 * (22 - m)) = (7 ^ (22 - m)) ^ 2 := by rw [mul_comm, pow_mul]
  rw [h9, h7]; ring

/-- **Corank-0 Hasse–Witt Classification on `M63 A`:**
    For ANY `Matrix99.ConwayAdj A`, ANY nonsingular `44 × 44` principal submatrix
    `M63|_{P,P}`, and ANY rational diagonalization `e` of `toQ (M63|_{P,P})`:
    `∀ i, 0 < e i` and `∀ p, p.Prime → hasse p hp e = w15c p`. -/
theorem full99_pivot44_hasse {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A)
    (P : Fin 44 → Fin 99) (hD : ((M63 A).submatrix P P).det ≠ 0)
    (e : Fin 44 → ℚ) (he : IsCongr (toQ ((M63 A).submatrix P P)) (diagonal e)) :
    (∀ i, 0 < e i) ∧ ∀ (p : ℕ) (hp : p.Prime), hasse p hp e = w15c p := by
  let sys := mkFull99LatticeSystem hA
  have hGL_pos := full99_GL_posQ sys
  have hGL_symQ : (toQ sys.G_L)ᵀ = toQ sys.G_L := by rw [← toQ_transpose, sys.hG_L_symm.eq]
  obtain ⟨d, hd0, hGL_d, _⟩ :=
    exists_diag_hasse_leadingMinors (toQ sys.G_L) hGL_symQ hGL_pos.leadingMinor_ne_zero
  have hw44 := full99_eigenlattice_w44 hA sys d hGL_d
  have h63_d : IsCongr ((63 : ℚ) • toQ sys.G_L) (diagonal fun i => 63 * d i) := by
    obtain ⟨Q1, R1, hQR, hRQ, hQ⟩ := hGL_d
    refine ⟨Q1, R1, hQR, hRQ, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, hQ]; ext i j; simp [diagonal_apply]
  have hc_d_e : IsCongr (diagonal fun i => 63 * d i) (diagonal e) :=
    h63_d.symm.trans ((congr_63GL_pivot44 sys P hD).trans he)
  have h63pos : ∀ i, 0 < 63 * d i := fun i => mul_pos (by norm_num) (hw44.1 i)
  have hpos_e : ∀ i, 0 < e i := fun i => by
    have hp := (posQ_diagonal h63pos).congr hc_d_e (Pi.single i 1) (by simp)
    rwa [single_one_dotProduct, mulVec_diagonal, Pi.single_eq_same, mul_one] at hp
  have hprod_sq : ∃ r : ℚ, r ≠ 0 ∧ ∏ i, d i = r ^ 2 := by
    obtain ⟨kG, hkG⟩ := full99_GL_det_isSquare hA sys
    obtain ⟨Q1, R1, hQR, _, hQ⟩ := hGL_d
    have hdet := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, toQ_det, hkG] at hdet
    have hQ0 : Q1.det ≠ 0 := fun h0 => by
      have := congrArg Matrix.det hQR
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
    have hk0 : (kG : ℚ) ≠ 0 := fun h0 => by
      have hG0 : sys.G_L.det = 0 := by rw [hkG, show kG = 0 by exact_mod_cast h0]; ring
      exact (Matrix.det_pos_of_symm_pos sys.G_L sys.hG_L_symm sys.hG_L_pos).ne' hG0
    refine ⟨Q1.det * (kG : ℚ), mul_ne_zero hQ0 hk0, ?_⟩
    rw [← hdet]; push_cast; ring
  refine ⟨hpos_e, fun p hp => ?_⟩
  rw [← hasse_congr_eq hp (fun i => (h63pos i).ne') hc_d_e,
    hasse_scale63_dim44 hp d hd0 hprod_sq, hw44.2.2 p hp]

/-- **Corank-0 Bareiss Form on `M63 A`:**
    For ANY `Matrix99.ConwayAdj A` and ANY nonsingular `44 × 44` principal submatrix `M63|_{P,P}`:
    all leading minors `D_k` (`k ≤ 44`) are nonzero and
    `∏_{1 ≤ k < 44} (D_k, -D_{k+1})_p = w15c p` for every prime `p`. -/
theorem full99_pivot44_leadingMinors_hasse {A : Matrix99 Nat} (hA : Matrix99.ConwayAdj A)
    (P : Fin 44 → Fin 99) (hD : ((M63 A).submatrix P P).det ≠ 0) :
    (∀ k ≤ 44, leadingMinor (toQ ((M63 A).submatrix P P)) k ≠ 0) ∧
    ∀ (p : ℕ) (hp : p.Prime),
      ∏ k ∈ Finset.Ico 1 44,
        hilbertSym p hp (leadingMinor (toQ ((M63 A).submatrix P P)) k)
          (-leadingMinor (toQ ((M63 A).submatrix P P)) (k + 1)) = w15c p := by
  let sys := mkFull99LatticeSystem hA
  have hpos63 : PosQ ((63 : ℚ) • toQ sys.G_L) := fun v hv => by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (by norm_num) (full99_GL_posQ sys v hv)
  have hposP : PosQ (toQ ((M63 A).submatrix P P)) := hpos63.congr (congr_63GL_pivot44 sys P hD)
  have hm := hposP.leadingMinor_ne_zero
  have hsymP : (toQ ((M63 A).submatrix P P))ᵀ = toQ ((M63 A).submatrix P P) := by
    rw [← toQ_transpose, transpose_submatrix, (M63_isSymm hA).eq]
  refine ⟨hm, fun p hp => ?_⟩
  obtain ⟨d, _, hd, hh⟩ := exists_diag_hasse_leadingMinors _ hsymP hm
  rw [← hh p hp]
  exact (full99_pivot44_hasse hA P hD d hd).2 p hp

end RationalW44

end Full99MilgramW44
end ConwayLattice

#print axioms ConwayLattice.Full99MilgramW44.rankMod7_M63_eq_rankMod7OnU
#print axioms ConwayLattice.Full99MilgramW44.milgram_rank44_det9_pow7
#print axioms ConwayLattice.Full99MilgramW44.exists_full99LatticeSystem
#print axioms ConwayLattice.Full99MilgramW44.full99_double_sided_milgram
#print axioms ConwayLattice.Full99MilgramW44.full99_double_sided_milgram_on_U
#print axioms ConwayLattice.Full99MilgramW44.full99_GL_det_isSquare
#print axioms ConwayLattice.Full99MilgramW44.full99_GL_posQ
#print axioms ConwayLattice.Full99MilgramW44.full99_eigenlattice_w44
#print axioms ConwayLattice.Full99MilgramW44.modelW44_invariants
#print axioms ConwayLattice.Full99MilgramW44.full99_pivot44_det_isSquare
#print axioms ConwayLattice.Full99MilgramW44.full99_pivot44_hasse
#print axioms ConwayLattice.Full99MilgramW44.full99_pivot44_leadingMinors_hasse
