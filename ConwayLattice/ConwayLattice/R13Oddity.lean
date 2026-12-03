/-
  ConwayLattice/R13Oddity.lean

  M1: Finite / algebraic layer of the Milgram route to `R13`.
  * `Root7`, `e7`, `gauss7`, `gauss7_sq` (`g² = -7`, without the sign of `g`)
  * `chi7` (Legendre symbol mod 7) and multiplicativity lemmas
  * `twisted_gauss7`, `diag_gauss7`
  * `milgram_phase`, `phase_of_milgram`, `r13_of_phase`
  * `sum_eq_sum_perp` (finite isotropic-subgroup lemma)
  * `quad_mod2_eq_diag`, `char_vector_of_diag`

  Status: PROVED (classical / choice-free per declaration; see `#print axioms` below).
  Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace ConwayLattice
namespace R13Oddity

open Finset

/-! ## Part A. The quadratic Gauss sum modulo 7, without its sign -/

section GaussA

variable {R : Type*} [CommRing R]

/-- `ζ` is a primitive 7th root of unity in the weak sense needed here. -/
structure Root7 (ζ : R) : Prop where
  pow7 : ζ ^ 7 = 1
  sum0 : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0

/-- The additive character `x ↦ ζ^x` on `ZMod 7`. -/
def e7 (ζ : R) (x : ZMod 7) : R := ζ ^ x.val

theorem pow_mod7 {ζ : R} (hζ : Root7 ζ) (n : ℕ) : ζ ^ (n % 7) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 7, pow_add, pow_mul, hζ.pow7, one_pow, one_mul]

theorem e7_zero (ζ : R) : e7 ζ 0 = 1 := by
  simp [e7]

theorem e7_add {ζ : R} (hζ : Root7 ζ) (x y : ZMod 7) :
    e7 ζ (x + y) = e7 ζ x * e7 ζ y := by
  unfold e7
  rw [ZMod.val_add, pow_mod7 hζ, pow_add]

theorem e7_sum {ζ : R} (hζ : Root7 ζ) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ZMod 7) : e7 ζ (∑ i ∈ s, f i) = ∏ i ∈ s, e7 ζ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [e7_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, e7_add hζ, ih]

/-- A sum over `ZMod 7`, written out. -/
theorem sum7 {M : Type*} [AddCommMonoid M] (f : ZMod 7 → M) :
    ∑ x, f x = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 :=
  Fin.sum_univ_seven f

/-- The quadratic Gauss sum `g = ∑_{x mod 7} ζ^(x²)`. -/
def gauss7 (ζ : R) : R := ∑ x : ZMod 7, e7 ζ (x * x)

theorem gauss7_eq (ζ : R) : gauss7 ζ = 1 + 2 * (ζ + ζ ^ 2 + ζ ^ 4) := by
  unfold gauss7
  rw [sum7]
  have v1 : ZMod.val (1 : ZMod 7) = 1 := rfl
  simp only [e7]
  norm_num [ZMod.val_mul, ZMod.val_ofNat, v1, ZMod.val_zero]
  ring

/-- **`g² = -7`**, from `ζ^7 = 1` and `1 + ζ + … + ζ^6 = 0` alone. -/
theorem gauss7_sq {ζ : R} (hζ : Root7 ζ) : gauss7 ζ ^ 2 = -7 := by
  rw [gauss7_eq]
  linear_combination (4 * ζ) * hζ.pow7 + 8 * hζ.sum0

end GaussA

/-! ## Part B. Twisted sums and the Legendre symbol modulo 7 -/

section GaussB

variable {R : Type*} [CommRing R]

/-- Legendre symbol modulo 7 as an integer: squares `{1, 2, 4}`, nonsquares `{3, 5, 6}`. -/
def chi7 (a : ZMod 7) : ℤ :=
  if a = 0 then 0 else if a = 1 ∨ a = 2 ∨ a = 4 then 1 else -1

theorem chi7_mul : ∀ a b : ZMod 7, chi7 (a * b) = chi7 a * chi7 b := by decide

theorem chi7_one : chi7 1 = 1 := by decide

/-- `2` is a square modulo 7 (`3² = 2`). -/
theorem chi7_two : chi7 2 = 1 := by decide

theorem chi7_two_pow (n : ℕ) : chi7 ((2 : ZMod 7) ^ n) = 1 := by
  induction n with
  | zero => simp [chi7_one]
  | succ n ih => rw [pow_succ, chi7_mul, ih, chi7_two, one_mul]

theorem chi7_sq_of_ne_zero : ∀ a : ZMod 7, a ≠ 0 → chi7 (a * a) = 1 := by decide

theorem chi7_prod {ι : Type*} (s : Finset ι) (f : ι → ZMod 7) :
    chi7 (∏ i ∈ s, f i) = ∏ i ∈ s, chi7 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi7_one]
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, chi7_mul, ih]

/-- `-1` is not a square modulo 7. -/
theorem chi7_neg_one : chi7 (-1) = -1 := by decide

theorem twisted_gauss7 {ζ : R} (hζ : Root7 ζ) (a : ZMod 7) (ha : a ≠ 0) :
    ∑ x : ZMod 7, e7 ζ (a * (x * x)) = (chi7 a : R) * gauss7 ζ := by
  rw [gauss7_eq, sum7]
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by
    revert a; decide
  have v1 : ZMod.val (1 : ZMod 7) = 1 := rfl
  have c1 : chi7 1 = 1 := by decide
  have c2 : chi7 2 = 1 := by decide
  have c3 : chi7 3 = -1 := by decide
  have c4 : chi7 4 = 1 := by decide
  have c5 : chi7 5 = -1 := by decide
  have c6 : chi7 6 = -1 := by decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [e7, c1, c2, c3, c4, c5, c6] <;>
    norm_num [ZMod.val_mul, ZMod.val_ofNat, v1, ZMod.val_zero] <;>
    first
    | ring1
    | linear_combination 2 * hζ.sum0

end GaussB

/-! ## Part C. Gauss sum of a nondegenerate diagonal form on `F₇^k` -/

section GaussC

variable {R : Type*} [CommRing R]

theorem diag_gauss7 {ζ : R} (hζ : Root7 ζ) {k : ℕ} (a : Fin k → ZMod 7) (ha : ∀ i, a i ≠ 0) :
    ∑ y : Fin k → ZMod 7, e7 ζ (∑ i, a i * (y i * y i)) =
      (∏ i, (chi7 (a i) : R)) * gauss7 ζ ^ k := by
  simp_rw [e7_sum hζ]
  rw [← Fintype.prod_sum (fun i (t : ZMod 7) => e7 ζ (a i * (t * t)))]
  simp_rw [twisted_gauss7 hζ _ (ha _)]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

end GaussC

/-! ## Part D. The phase equation -/

section Phase

variable {R : Type*} [CommRing R]

/-- If `I² = -1`, `u² = -1`, `ε = ±1`, `2 ≠ 0` and `I · ε · u^k = -I`, then `k` is even and
`ε = (-1)^(k/2 + 1)`. The sign of `u` (i.e. of the Gauss sum) is not used. -/
theorem milgram_phase (I u ε : R) (hI : I ^ 2 = -1) (hu : u ^ 2 = -1) (h2 : (2 : R) ≠ 0)
    (hε : ε = 1 ∨ ε = -1) (k : ℕ) (h : I * ε * u ^ k = -I) :
    k % 2 = 0 ∧ ε = (-1) ^ (k / 2 + 1) := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hc : u ^ (2 * m) = (-1) ^ m := by rw [pow_mul, hu]
    rw [hc] at h
    have hc2 : ((-1 : R) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine ⟨by omega, ?_⟩
    have hm : 2 * m / 2 = m := by omega
    rw [hm, pow_succ]
    have h1 : ε * (-1) ^ m + 1 = 0 := by
      linear_combination (-I) * h + (ε * (-1) ^ m + 1) * hI
    linear_combination ((-1 : R) ^ m) * h1 - ε * hc2
  · exfalso
    apply h2
    have hc : u ^ (2 * m + 1) = (-1) ^ m * u := by rw [pow_succ, pow_mul, hu]
    rw [hc] at h
    have hc2 : ((-1 : R) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h1 : ε * (-1) ^ m * u + 1 = 0 := by
      linear_combination (-I) * h + (ε * (-1) ^ m * u + 1) * hI
    linear_combination ((-1 : R) ^ m) ^ 2 * u ^ 2 * hε2 + u ^ 2 * hc2 + hu -
      (ε * (-1) ^ m * u - 1) * h1

/-- **Milgram's equation, specialized.** In a field `K`, suppose `I² = -1`, `g² = -7`,
`s² = 7`, `s ≠ 0`, `ε = ±1`, and `2 · I · (ε · g^k) = 2 · s^k · (-I)`.
Then `k` is even and `ε = (-1)^(k/2+1)`. -/
theorem phase_of_milgram {K : Type*} [Field K] (I g s ε : K) (hI : I ^ 2 = -1)
    (hg : g ^ 2 = -7) (hs : s ^ 2 = 7) (hs0 : s ≠ 0) (h2 : (2 : K) ≠ 0)
    (hε : ε = 1 ∨ ε = -1) (k : ℕ) (hM : 2 * I * (ε * g ^ k) = 2 * s ^ k * (-I)) :
    k % 2 = 0 ∧ ε = (-1) ^ (k / 2 + 1) := by
  set u := g / s with hu_def
  have hu : u ^ 2 = -1 := by
    rw [hu_def, div_pow, hg, hs]
    have h7 : (7 : K) ≠ 0 := by rw [← hs]; exact pow_ne_zero 2 hs0
    rw [neg_div, div_self h7]
  have hgk : g ^ k = u ^ k * s ^ k := by
    rw [← mul_pow, hu_def, div_mul_cancel₀ g hs0]
  apply milgram_phase I u ε hI hu h2 hε k
  have hsk : (2 : K) * s ^ k ≠ 0 := mul_ne_zero h2 (pow_ne_zero k hs0)
  apply mul_left_cancel₀ hsk
  rw [hgk] at hM
  linear_combination hM

end Phase

/-! ## Part E. The `r = 15 - k` form -/

/-- From the phase conclusion, with `ε = +1` forced at `k = 0` and `k ≤ 15`:
`r = 15 - k` is odd, `r ≤ 13`, and `r = 13 → ε = +1`. -/
theorem r13_of_phase {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) (ε : R) (k : ℕ) (hk : k ≤ 15)
    (hphase : k % 2 = 0 ∧ ε = (-1) ^ (k / 2 + 1)) (hk0 : k = 0 → ε = 1) :
    (15 - k) % 2 = 1 ∧ 15 - k ≤ 13 ∧ (15 - k = 13 → ε = 1) := by
  obtain ⟨hev, hε⟩ := hphase
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · exfalso
      have hk0' : k = 0 := by omega
      have h1 := hk0 hk0'
      rw [hε, hk0'] at h1
      apply h2
      linear_combination -h1
    · exact hge
  refine ⟨by omega, by omega, fun h13 => ?_⟩
  have hk' : k = 2 := by omega
  rw [hε, hk']
  norm_num

/-! ## Part F. The isotropic-subgroup (overlattice) lemma -/

section Perp

variable {D : Type*} [AddCommGroup D] [Fintype D] {R : Type*} [CommRing R] [IsDomain R]

theorem sum_eq_sum_perp (H : Finset D) (f : D → R) (c : D → D → R) (P : D → Prop)
    [DecidablePred P] (hH : (H.card : R) ≠ 0)
    (hshift : ∀ x, ∀ h ∈ H, f (x + h) = f x * c x h)
    (horth : ∀ x, ∑ h ∈ H, c x h = if P x then (H.card : R) else 0) :
    ∑ x, f x = ∑ x ∈ univ.filter P, f x := by
  apply mul_left_cancel₀ hH
  have key : ∀ h : D, ∑ x, f x = ∑ x, f (x + h) := fun h =>
    (Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _ => rfl)).symm
  calc (H.card : R) * ∑ x, f x = ∑ h ∈ H, ∑ x, f x := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ h ∈ H, ∑ x, f (x + h) := sum_congr rfl (fun h _ => key h)
    _ = ∑ h ∈ H, ∑ x, f x * c x h :=
        sum_congr rfl (fun h hh => sum_congr rfl (fun x _ => hshift x h hh))
    _ = ∑ x, f x * ∑ h ∈ H, c x h := by rw [sum_comm]; simp_rw [mul_sum]
    _ = ∑ x, (if P x then (H.card : R) * f x else 0) := by
        refine sum_congr rfl (fun x _ => ?_)
        rw [horth x]; split_ifs <;> ring
    _ = (H.card : R) * ∑ x ∈ univ.filter P, f x := by rw [← sum_filter, mul_sum]

end Perp

/-! ## Part G. Characteristic vectors of a symmetric integer matrix -/

section CharVec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over `ZMod 2`, the quadratic form of a symmetric matrix is its diagonal part. -/
theorem quad_mod2_eq_diag (M : ι → ι → ZMod 2) (hM : ∀ a b, M a b = M b a) (z : ι → ZMod 2) :
    ∑ a, ∑ b, z a * M a b * z b = ∑ a, M a a * z a := by
  rw [← Finset.sum_product' (f := fun a b => z a * M a b * z b)]
  rw [← sum_filter_add_sum_filter_not (univ ×ˢ univ) (fun p : ι × ι => p.1 = p.2)]
  have hoff : ∑ p ∈ (univ ×ˢ univ).filter (fun p : ι × ι => ¬ p.1 = p.2),
      z p.1 * M p.1 p.2 * z p.2 = 0 := by
    refine sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p _
      have two : ∀ t : ZMod 2, t + t = 0 := by decide
      rw [hM p.2 p.1]
      have e : z p.2 * M p.1 p.2 * z p.1 = z p.1 * M p.1 p.2 * z p.2 := by ring
      rw [e]; exact two _
    · intro p hp _ heq
      simp only [mem_filter] at hp
      apply hp.2
      have := congrArg Prod.fst heq
      simpa using this.symm
    · intro p hp
      simp only [mem_filter, mem_product, mem_univ, true_and] at hp ⊢
      exact fun h => hp h.symm
    · intro p _; rfl
  rw [hoff, add_zero]
  rw [sum_filter, Finset.sum_product]
  refine sum_congr rfl (fun a _ => ?_)
  simp only [Finset.sum_ite_eq, mem_univ, if_true]
  have idem : ∀ t : ZMod 2, t * t = t := by decide
  calc z a * M a a * z a = M a a * (z a * z a) := by ring
    _ = M a a * z a := by rw [idem]

/-- If `∑_b M_ab v₀_b ≡ M_aa (mod 2)` for every `a`, then `w = M v₀` is a characteristic vector
of the integral form `B(x, y) = xᵀ M y`. -/
theorem char_vector_of_diag (M : ι → ι → ℤ) (hM : ∀ a b, M a b = M b a) (v0 : ι → ℤ)
    (hdiag : ∀ a, ((∑ b, M a b * v0 b : ℤ) : ZMod 2) = (M a a : ZMod 2)) (z : ι → ℤ) :
    ((∑ a, ∑ b, z a * M a b * z b : ℤ) : ZMod 2) =
      ((∑ a, ∑ b, v0 a * M a b * z b : ℤ) : ZMod 2) := by
  push_cast
  rw [quad_mod2_eq_diag (fun a b => (M a b : ZMod 2)) (fun a b => by rw [hM a b])]
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  have hb := hdiag b
  push_cast at hb
  calc (M b b : ZMod 2) * (z b : ZMod 2) = (∑ a, (M b a : ZMod 2) * (v0 a : ZMod 2)) * z b := by
        rw [hb]
    _ = ∑ a, (v0 a : ZMod 2) * (M a b : ZMod 2) * (z b : ZMod 2) := by
        rw [sum_mul]
        refine sum_congr rfl (fun a _ => ?_)
        rw [hM b a]; ring

end CharVec

end R13Oddity
end ConwayLattice

#print axioms ConwayLattice.R13Oddity.gauss7_sq
#print axioms ConwayLattice.R13Oddity.diag_gauss7
#print axioms ConwayLattice.R13Oddity.phase_of_milgram
#print axioms ConwayLattice.R13Oddity.r13_of_phase
#print axioms ConwayLattice.R13Oddity.char_vector_of_diag
