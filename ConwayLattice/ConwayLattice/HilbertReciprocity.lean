/-
  Wave 6, Track 2, Layer 2C (pure part).

  * Hilbert reciprocity (product formula) for the explicit-formula symbol, from quadratic
    reciprocity and the two supplementary laws.
  * Diagonalisation over `ℤ_(p)` (`p` odd) of an integer symmetric matrix with `p ∤ det`,
    and `hasse p = 1` for it.
  * Positive-definiteness helpers.
-/
import ConwayLattice.HasseWittInvariance
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Data.Nat.PrimeFin

namespace ConwayLattice
namespace HilbertWitt

open Matrix ConwayLattice.MsSHasseW15

/-! ## 1. Reciprocity -/

/-- `hilbertSym` extended by `1` at non-primes, so that it can be multiplied over a `Finset ℕ`. -/
def hsym (p : ℕ) (a b : ℚ) : ℤ := if hp : p.Prime then hilbertSym p hp a b else 1

/-- The Hilbert symbol at the real place. -/
def hilbertInf (a b : ℚ) : ℤ := if a < 0 ∧ b < 0 then -1 else 1

lemma hsym_prime {p : ℕ} (hp : p.Prime) (a b : ℚ) : hsym p a b = hilbertSym p hp a b :=
  dif_pos hp

lemma hsym_symm (p : ℕ) (a b : ℚ) : hsym p a b = hsym p b a := by
  unfold hsym
  split
  · exact hilbertSym_symm _ _ _
  · rfl

lemma hsym_mul_left (p : ℕ) {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hsym p (a * b) c = hsym p a c * hsym p b c := by
  unfold hsym
  split
  · exact hilbertSym_mul_left _ ha hb hc
  · rfl

lemma hsym_one_left (p : ℕ) {b : ℚ} (hb : b ≠ 0) : hsym p 1 b = 1 := by
  unfold hsym
  split
  · exact hilbertSym_one_left _ hb
  · rfl

lemma hilbertInf_symm (a b : ℚ) : hilbertInf a b = hilbertInf b a :=
  if_congr and_comm rfl rfl

lemma hilbertInf_mul_left {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertInf (a * b) c = hilbertInf a c * hilbertInf b c := by
  have key : a * b < 0 ↔ ¬ (a < 0 ↔ b < 0) := by
    rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
    · simp [h1, h2, (mul_pos_of_neg_of_neg h1 h2).not_gt]
    · simp [h1, h2.not_gt, mul_neg_of_neg_of_pos h1 h2]
    · simp [h1.not_gt, h2, mul_neg_of_pos_of_neg h1 h2]
    · simp [h1.not_gt, h2.not_gt, (mul_pos h1 h2).le]
  unfold hilbertInf
  by_cases x : a < 0 <;> by_cases y : b < 0 <;> by_cases z : c < 0 <;> simp [key, x, y, z]

private lemma not_dvd_neg_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ (-1) := by
  rw [dvd_neg]; exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one

private lemma not_dvd_one' {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 :=
  (Nat.prime_iff_prime_int.mp hp).not_dvd_one

private lemma not_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    ¬ (p : ℤ) ∣ (q : ℤ) := fun d =>
  h ((Nat.prime_dvd_prime_iff_eq hp hq).mp (by exact_mod_cast d))

/-- Odd primes see `p`-unit integers trivially. -/
lemma hsym_unit {p : ℕ} (h2 : p ≠ 2) {m n : ℤ} (hm : p.Prime → ¬ (p : ℤ) ∣ m)
    (hn : p.Prime → ¬ (p : ℤ) ∣ n) : hsym p m n = 1 := by
  unfold hsym
  split
  case isFalse => rfl
  case isTrue hp =>
    have : Fact p.Prime := ⟨hp⟩
    have m0 : m ≠ 0 := fun e => hm hp (e ▸ dvd_zero _)
    have n0 : n ≠ 0 := fun e => hn hp (e ▸ dvd_zero _)
    have e : hilInt p hp m n = serreSym p 0 m 0 n := by
      rw [← hilInt_decomp hp 0 0 (hm hp) (hn hp), pow_zero, one_mul, one_mul]
    rw [hilbertSym_intCast hp m0 n0, e, serreSym_odd h2, Nat.mul_zero, Nat.zero_mul, pow_zero,
      pow_zero, pow_zero, one_mul, one_mul]

private lemma hsym_val {p : ℕ} (hp : p.Prime) (α β : ℕ) {u v : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (hv : ¬ (p : ℤ) ∣ v) {m n : ℤ} (hm : m = (p : ℤ) ^ α * u) (hn : n = (p : ℤ) ^ β * v)
    [Fact p.Prime] : hsym p m n = serreSym p α u β v := by
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have u0 : u ≠ 0 := fun e => hu (e ▸ dvd_zero _)
  have v0 : v ≠ 0 := fun e => hv (e ▸ dvd_zero _)
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero (pow_ne_zero _ p0) u0
  have n0 : n ≠ 0 := hn ▸ mul_ne_zero (pow_ne_zero _ p0) v0
  rw [hsym_prime hp, hilbertSym_intCast hp m0 n0, hm, hn, hilInt_decomp hp α β hu hv]

private lemma prod_support (S T : Finset ℕ) (hTS : T ⊆ S) (hT : 2 ∈ T) (m n : ℤ)
    (h : ∀ p, p.Prime → p ∉ T → ¬ (p : ℤ) ∣ m ∧ ¬ (p : ℤ) ∣ n) :
    ∏ p ∈ S, hsym p m n = ∏ p ∈ T, hsym p m n := by
  refine (Finset.prod_subset hTS fun p _ hp => ?_).symm
  exact hsym_unit (fun e => hp (by rw [e]; exact hT)) (fun q => (h p q hp).1) (fun q => (h p q hp).2)

section Generators

variable (S : Finset ℕ) (h2S : 2 ∈ S)
include h2S

private lemma rec_neg_one_neg_one : ∏ p ∈ S, hsym p ((-1 : ℤ)) ((-1 : ℤ)) = -1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [prod_support S {2} (by simpa using h2S) (by simp) _ _
    (fun p hp _ => ⟨not_dvd_neg_one hp, not_dvd_neg_one hp⟩), Finset.prod_singleton,
    hsym_prime Nat.prime_two,
    hilbertSym_two_eq_hil2 (by decide : Odd (-1 : ℤ)) (by decide : Odd (-1 : ℤ))]
  decide

private lemma rec_two_neg_one : ∏ p ∈ S, hsym p ((2 : ℤ)) ((-1 : ℤ)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [prod_support S {2} (by simpa using h2S) (by simp) _ _ (fun p hp hpT => ⟨by
      exact not_dvd_prime hp Nat.prime_two (by simpa using hpT), not_dvd_neg_one hp⟩),
    Finset.prod_singleton,
    hsym_val Nat.prime_two 1 0 (u := 1) (v := -1) (by decide) (by decide) (by norm_num)
      (by norm_num),
    serreSym_two (by decide) (by decide)]
  decide

private lemma rec_odd_neg_one {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hqS : q ∈ S) :
    ∏ p ∈ S, hsym p (q : ℤ) ((-1 : ℤ)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact q.Prime := ⟨hq⟩
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left h2
  have oq : Odd (q : ℤ) := by exact_mod_cast Nat.odd_iff.mpr hodd
  rw [prod_support S {2, q} (by simp [Finset.insert_subset_iff, h2S, hqS]) (by simp) _ _
    (fun p hp hpT => ⟨not_dvd_prime hp hq (by simp at hpT; exact hpT.2), not_dvd_neg_one hp⟩),
    Finset.prod_pair h2.symm, hsym_prime Nat.prime_two,
    hilbertSym_two_eq_hil2 oq (by decide : Odd (-1 : ℤ)),
    hsym_val hq 1 0 (u := 1) (v := -1) (not_dvd_one' hq) (not_dvd_neg_one hq) (by ring) (by ring),
    serreSym_odd h2, legendreSym.at_neg_one h2, ZMod.χ₄_eq_neg_one_pow hodd]
  simp only [Nat.zero_mul, pow_zero, pow_one, one_mul]
  have hh : hil2 (q : ℤ) (-1) = (-1) ^ (q / 2) := by
    have m4 : (-1 : ℤ) % 4 = 3 := by decide
    unfold hil2
    simp only [m4, and_true]
    split
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
    · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega))]
  rw [hh, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

private lemma rec_two_odd {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hqS : q ∈ S) :
    ∏ p ∈ S, hsym p ((2 : ℤ)) (q : ℤ) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact q.Prime := ⟨hq⟩
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left h2
  have oq : Odd (q : ℤ) := by exact_mod_cast Nat.odd_iff.mpr hodd
  have nd2q : ¬ ((2 : ℕ) : ℤ) ∣ (q : ℤ) := not_dvd_prime Nat.prime_two hq h2.symm
  have ndq2 : ¬ (q : ℤ) ∣ 2 := by exact_mod_cast not_dvd_prime hq Nat.prime_two h2
  rw [prod_support S {2, q} (by simp [Finset.insert_subset_iff, h2S, hqS]) (by simp) _ _
    (fun p hp hpT => by
      simp at hpT
      exact ⟨by exact_mod_cast not_dvd_prime hp Nat.prime_two hpT.1, not_dvd_prime hp hq hpT.2⟩),
    Finset.prod_pair h2.symm,
    hsym_val Nat.prime_two 1 0 (u := 1) (v := (q : ℤ)) (by decide) nd2q (by norm_num) (by ring),
    hsym_val hq 0 1 (u := 2) (v := 1) ndq2 (not_dvd_one' hq) (by ring) (by ring),
    serreSym_two (by decide) oq, serreSym_odd h2, legendreSym.at_two h2]
  have h1 : hil2 1 (q : ℤ) = 1 := if_neg fun h => absurd h.1 (by decide)
  have hc : ZMod.χ₈ ((q : ℤ) : ZMod 8) = ZMod.χ₈ (q : ZMod 8) := by rw [Int.cast_natCast]
  have hs : ZMod.χ₈ (q : ZMod 8) * ZMod.χ₈ (q : ZMod 8) = 1 := by
    rw [← hc, ← neg_one_pow_omgS oq, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  simp only [h1, hc, Nat.zero_mul, pow_zero, pow_one, one_mul, mul_one, hs]

private lemma rec_odd_odd {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (q2 : q ≠ 2) (r2 : r ≠ 2)
    (hqr : q ≠ r) (hqS : q ∈ S) (hrS : r ∈ S) :
    ∏ p ∈ S, hsym p (q : ℤ) (r : ℤ) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have qodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left q2
  have rodd : r % 2 = 1 := hr.eq_two_or_odd.resolve_left r2
  have oq : Odd (q : ℤ) := by exact_mod_cast Nat.odd_iff.mpr qodd
  have or' : Odd (r : ℤ) := by exact_mod_cast Nat.odd_iff.mpr rodd
  rw [prod_support S {2, q, r} (by simp [Finset.insert_subset_iff, h2S, hqS, hrS]) (by simp) _ _
    (fun p hp hpT => by
      simp at hpT
      exact ⟨not_dvd_prime hp hq hpT.2.1, not_dvd_prime hp hr hpT.2.2⟩),
    Finset.prod_insert (by simp [q2.symm, r2.symm]), Finset.prod_pair hqr,
    hsym_prime Nat.prime_two, hilbertSym_two_eq_hil2 oq or',
    hsym_val hq 1 0 (u := 1) (v := (r : ℤ)) (not_dvd_one' hq) (not_dvd_prime hq hr hqr) (by ring)
      (by ring),
    hsym_val hr 0 1 (u := (q : ℤ)) (v := 1) (not_dvd_prime hr hq hqr.symm) (not_dvd_one' hr)
      (by ring) (by ring),
    serreSym_odd q2, serreSym_odd r2]
  simp only [Nat.zero_mul, pow_zero, pow_one, one_mul, mul_one]
  rw [legendreSym.quadratic_reciprocity r2 q2 hqr.symm]
  have hh : hil2 (q : ℤ) (r : ℤ) = (-1) ^ (r / 2 * (q / 2)) := by
    unfold hil2
    split
    case isTrue h =>
      rw [Odd.neg_one_pow]
      exact (Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega))
    case isFalse h =>
      rw [Even.neg_one_pow]
      rcases (show q % 4 = 1 ∨ r % 4 = 1 by omega) with e | e
      · exact (Nat.even_iff.mpr (show q / 2 % 2 = 0 by omega)).mul_left _
      · exact (Nat.even_iff.mpr (show r / 2 % 2 = 0 by omega)).mul_right _
  rw [hh, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

end Generators

/-- Multiplicative induction over nonzero integers supported on `S`. -/
private lemma int_induction (S : Finset ℕ) (P : ℤ → Prop) (h1 : P 1) (hm1 : P (-1))
    (hq : ∀ q : ℕ, q.Prime → q ∈ S → P q)
    (hmul : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → P a → P b → P (a * b))
    {m : ℤ} (hm : m ≠ 0) (hS : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ m → q ∈ S) : P m := by
  have nat : ∀ k : ℕ, k ≠ 0 → (∀ q : ℕ, q.Prime → q ∣ k → q ∈ S) → P k := by
    intro k
    induction k using induction_on_primes with
    | zero => intro h; exact absurd rfl h
    | one => intro _ _; exact h1
    | prime_mul p a hp ih =>
      intro h0 hs
      have a0 : a ≠ 0 := fun e => h0 (by rw [e, mul_zero])
      rw [Nat.cast_mul]
      exact hmul _ _ (by exact_mod_cast hp.ne_zero) (by exact_mod_cast a0)
        (hq p hp (hs p hp (dvd_mul_right _ _)))
        (ih a0 fun q q' d => hs q q' (d.mul_left _))
  have habs := nat m.natAbs (Int.natAbs_ne_zero.mpr hm)
    fun q q' d => hS q q' (Int.natCast_dvd.mpr d)
  rcases Int.natAbs_eq m with e | e
  · rw [e]; exact habs
  · rw [e, neg_eq_neg_one_mul]
    exact hmul _ _ (by decide) (by exact_mod_cast Int.natAbs_ne_zero.mpr hm) hm1 habs

private def Recip (S : Finset ℕ) (m n : ℤ) : Prop := ∏ p ∈ S, hsym p m n = hilbertInf m n

private lemma Recip.symm {S : Finset ℕ} {m n : ℤ} (h : Recip S m n) : Recip S n m := by
  unfold Recip at h ⊢
  rw [hilbertInf_symm, ← h]
  exact Finset.prod_congr rfl fun p _ => hsym_symm _ _ _

private lemma Recip.mul {S : Finset ℕ} {a b n : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0)
    (h1 : Recip S a n) (h2 : Recip S b n) : Recip S (a * b) n := by
  have a' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have b' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have n' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  unfold Recip at h1 h2 ⊢
  rw [Int.cast_mul, hilbertInf_mul_left a' b', ← h1, ← h2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => hsym_mul_left p a' b' n'

private lemma Recip.one (S : Finset ℕ) {n : ℤ} (hn : n ≠ 0) : Recip S 1 n := by
  have n' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  unfold Recip
  rw [Int.cast_one, Finset.prod_eq_one fun p _ => hsym_one_left p n']
  exact (if_neg fun h => absurd h.1 (by norm_num)).symm

private lemma recip_int (S : Finset ℕ) (h2S : 2 ∈ S) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hSm : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ m → q ∈ S)
    (hSn : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ∈ S) : Recip S m n := by
  have inf_pos : ∀ (a : ℤ) (q : ℕ), hilbertInf a ((q : ℤ) : ℚ) = 1 := fun a q =>
    if_neg fun h => absurd h.2 (by rw [Int.cast_natCast]; exact not_lt.mpr (Nat.cast_nonneg q))
  have nn : Recip S (-1) (-1) := by
    unfold Recip
    rw [rec_neg_one_neg_one S h2S]
    exact (if_pos (by norm_num)).symm
  have nq : ∀ q : ℕ, q.Prime → q ∈ S → Recip S (-1) q := by
    intro q hq hqS
    refine Recip.symm ?_
    unfold Recip
    rw [hilbertInf_symm, inf_pos]
    by_cases h : q = 2
    · subst h; exact rec_two_neg_one S h2S
    · exact rec_odd_neg_one S h2S hq h hqS
  have qq : ∀ q r : ℕ, q.Prime → r.Prime → q ∈ S → r ∈ S → Recip S q r := by
    intro q r hq hr hqS hrS
    have base : ∏ p ∈ S, hsym p (q : ℤ) (r : ℤ) = 1 := by
      by_cases hqr : q = r
      · subst hqr
        have q0 : ((q : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
        have self : ∀ p, hsym p (q : ℤ) (q : ℤ) = hsym p (q : ℤ) ((-1 : ℤ)) := by
          intro p
          unfold hsym
          split
          · rw [Int.cast_neg, Int.cast_one]; exact hilbertSym_self _ q0
          · rfl
        rw [Finset.prod_congr rfl fun p _ => self p]
        by_cases h : q = 2
        · subst h; exact rec_two_neg_one S h2S
        · exact rec_odd_neg_one S h2S hq h hqS
      by_cases h : q = 2
      · subst h; exact rec_two_odd S h2S hr (Ne.symm hqr) hrS
      by_cases h' : r = 2
      · subst h'
        rw [Finset.prod_congr rfl fun p _ => hsym_symm p _ _]
        exact rec_two_odd S h2S hq h hqS
      exact rec_odd_odd S h2S hq hr h h' hqr hqS hrS
    unfold Recip
    rw [base, inf_pos]
  have gen : ∀ g : ℤ, g ≠ 0 → Recip S g (-1) → (∀ r : ℕ, r.Prime → r ∈ S → Recip S g r) →
      Recip S g n := by
    intro g g0 h1 h2
    refine int_induction S (Recip S g) (Recip.one S g0).symm h1 h2 (fun a b a0 b0 x y => ?_) hn hSn
    exact (Recip.mul a0 b0 g0 x.symm y.symm).symm
  refine int_induction S (fun m => Recip S m n) (Recip.one S hn) ?_ (fun q hq hqS => ?_)
    (fun a b a0 b0 x y => Recip.mul a0 b0 hn x y) hm hSm
  · exact gen (-1) (by decide) nn nq
  · exact gen q (by exact_mod_cast hq.ne_zero) (nq q hq hqS).symm fun r hr hrS => qq q r hq hr hqS hrS

lemma hsym_intRep (p : ℕ) {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hsym p a b = hsym p (intRep a) (intRep b) := by
  unfold hsym
  split
  case isFalse => rfl
  case isTrue hp => rw [hilbertSym_intCast hp (intRep_ne_zero ha) (intRep_ne_zero hb)]; rfl

lemma intRep_neg_iff (a : ℚ) : (intRep a : ℚ) < 0 ↔ a < 0 := by
  have : (0 : ℚ) < (a.den : ℚ) ^ 2 := pow_pos (by exact_mod_cast a.den_pos) 2
  rw [intRep_cast, ← not_le, ← not_le, mul_nonneg_iff_of_pos_right this]

/-- **Hilbert reciprocity**: `∏_{p ∈ S} (a, b)_p = (a, b)_∞` for any finite `S` containing `2`
    and every prime dividing a numerator or denominator of `a` or `b`. -/
theorem hilbert_reciprocity (S : Finset ℕ) (h2S : 2 ∈ S) {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hSa : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ intRep a → q ∈ S)
    (hSb : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ intRep b → q ∈ S) :
    ∏ p ∈ S, hsym p a b = hilbertInf a b := by
  have h := recip_int S h2S (intRep_ne_zero ha) (intRep_ne_zero hb) hSa hSb
  rw [Finset.prod_congr rfl fun p _ => hsym_intRep p ha hb]
  exact h.trans (if_congr (and_congr (intRep_neg_iff a) (intRep_neg_iff b)) rfl rfl)

/-- `hasse` extended by `1` at non-primes. -/
def hasseN (p : ℕ) {n : ℕ} (d : Fin n → ℚ) : ℤ := ∏ i, ∏ j ∈ Finset.Ioi i, hsym p (d i) (d j)

lemma hasseN_prime {p : ℕ} (hp : p.Prime) {n : ℕ} (d : Fin n → ℚ) : hasseN p d = hasse p hp d :=
  Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => hsym_prime hp _ _

/-- Product formula for the Hasse invariant of a positive diagonal form. -/
theorem hasse_reciprocity_pos (S : Finset ℕ) (h2S : 2 ∈ S) {n : ℕ} (d : Fin n → ℚ)
    (hd : ∀ i, 0 < d i) (hS : ∀ i, ∀ q : ℕ, q.Prime → (q : ℤ) ∣ intRep (d i) → q ∈ S) :
    ∏ p ∈ S, hasseN p d = 1 := by
  unfold hasseN
  rw [Finset.prod_comm]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [hilbert_reciprocity S h2S (hd i).ne' (hd j).ne' (hS i) (hS j)]
  exact if_neg fun h => absurd h.1 (hd i).not_gt

/-! ## 2. Odd primes not dividing the determinant -/

/-- Over `ℤ_(p)`, `p` odd: `p ∤ det A` implies a diagonalisation with `p`-unit entries. -/
theorem odd_prime_diagonalizes {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.IsSymm → ¬ (p : ℤ) ∣ A.det →
      ∃ d : Fin n → ℤ, (∀ i, ¬ (p : ℤ) ∣ d i) ∧
        IsCongr (toQ A) (diagonal fun i => (d i : ℚ)) := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : Fact p.Prime := ⟨hp⟩
  have toQdet : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℤ),
      (toQ X).det = (X.det : ℚ) := fun X => (RingHom.map_det (Int.castRingHom ℚ) X).symm
  intro n
  induction n with
  | zero =>
    intro A _ _
    refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
    have : toQ A = diagonal fun i : Fin 0 => ((i.elim0 : ℤ) : ℚ) := by ext i; exact i.elim0
    rw [← this]; exact isCongr_refl _
  | succ n ih =>
    intro A hA hdet
    have hA0 : A.det ≠ 0 := fun e => hdet (e ▸ dvd_zero _)
    have step : ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, B.IsSymm ∧ B.det = A.det ∧
        IsCongr (toQ A) (toQ B) ∧ ¬ (p : ℤ) ∣ B 0 0 := by
      have move : ∀ (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ), B.IsSymm → B.det = A.det →
          IsCongr (toQ A) (toQ B) → ∀ i, ¬ (p : ℤ) ∣ B i i →
          ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, B.IsSymm ∧ B.det = A.det ∧
            IsCongr (toQ A) (toQ B) ∧ ¬ (p : ℤ) ∣ B 0 0 := by
        intro B hB hd hc i hi
        let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
        refine ⟨B.submatrix e e, hB.submatrix e, by rw [det_submatrix_equiv_self, hd], ?_, ?_⟩
        · exact hc.trans (isCongr_reindex (toQ B) e)
        · simpa [e] using hi
      by_cases hdiag : ∃ i, ¬ (p : ℤ) ∣ A i i
      · obtain ⟨i, hi⟩ := hdiag
        exact move A hA rfl (isCongr_refl _) i hi
      push Not at hdiag
      obtain ⟨i, j, hij⟩ : ∃ i j, ¬ (p : ℤ) ∣ A i j := by
        by_contra h
        push Not at h
        apply hdet
        rw [det_apply']
        exact Finset.dvd_sum fun σ _ => Dvd.dvd.mul_left
          (dvd_trans (h (σ 0) 0) (Finset.dvd_prod_of_mem (fun k => A (σ k) k) (Finset.mem_univ 0))) _
      have hne : i ≠ j := fun e => hij (e ▸ hdiag i)
      let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := transvection i j 1
      have hU : U.det = 1 := det_transvection_of_ne i j hne 1
      have hBd : (U * A * Uᵀ).det = A.det := by
        rw [det_mul, det_mul, det_transpose, hU, one_mul, mul_one]
      have hBs : (U * A * Uᵀ).IsSymm := by
        unfold Matrix.IsSymm
        rw [transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
      have hc : IsCongr (toQ A) (toQ (U * A * Uᵀ)) := by
        refine isCongr_of_det (Equiv.refl _) _ _ (toQ U) ?_ ?_
        · simp only [toQ, Matrix.map_mul, ← transpose_map]
        · rw [toQdet, hBd]; exact_mod_cast hA0
      have hii : (U * A * Uᵀ) i i = A i i + A i j + (A j i + A j j) := by
        have ht : Uᵀ = transvection j i 1 := by
          simp only [U, transvection, transpose_add, transpose_one, transpose_single]
        rw [ht, mul_transvection_apply_same, one_mul]
        simp only [U, transvection_mul_apply_same, one_mul]
        ring
      refine move _ hBs hBd hc i fun h => hij ?_
      rw [hii, hA.apply i j] at h
      have h3 : (p : ℤ) ∣ 2 * A i j := by
        have := dvd_sub (dvd_sub h (hdiag i)) (hdiag j)
        have e : A i i + A i j + (A i j + A j j) - A i i - A j j = 2 * A i j := by ring
        rwa [e] at this
      refine (pp.dvd_or_dvd h3).resolve_left fun h => h2 ?_
      have : p ∣ 2 := by exact_mod_cast h
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
    obtain ⟨B, hB, hBd, hAB, ha⟩ := step
    obtain ⟨a, had⟩ : ∃ a, a = B 0 0 := ⟨_, rfl⟩
    rw [← had] at ha
    have a0 : a ≠ 0 := fun e => ha (e ▸ dvd_zero _)
    let c : Fin n → ℤ := fun l => B l.succ 0
    let C : Matrix (Fin n) (Fin n) ℤ :=
      Matrix.of fun l l' => a * (a * B l.succ l'.succ - c l * c l')
    have hC : C.IsSymm := by
      ext l l'
      simp only [C, transpose_apply, of_apply, hB.apply l.succ l'.succ]
      ring
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    have el : ∀ x : Fin 1, e (Sum.inl x) = 0 := by
      intro x; rw [Subsingleton.elim x 0]; rfl
    have er : ∀ l : Fin n, e (Sum.inr l) = l.succ := by
      intro l; exact Fin.ext (by simp [e])
    let L : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℤ :=
      fromBlocks 1 0 (Matrix.of fun l _ => -c l) (diagonal fun _ => a)
    let G : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℤ :=
      fromBlocks (diagonal fun _ => a) 0 0 C
    have hBb : B.submatrix e e = fromBlocks (diagonal fun _ => a)
        (Matrix.of fun _ l => c l) (Matrix.of fun l _ => c l)
        (B.submatrix Fin.succ Fin.succ) := by
      ext (x | x) (y | y)
      · rw [Subsingleton.elim x y]
        simp only [submatrix_apply, el, fromBlocks_apply₁₁, diagonal_apply_eq, had]
      · simp only [submatrix_apply, el, er, fromBlocks_apply₁₂, of_apply, c, hB.apply y.succ 0]
      · simp only [submatrix_apply, el, er, fromBlocks_apply₂₁, of_apply, c]
      · simp only [submatrix_apply, er, fromBlocks_apply₂₂]
    have hLB : L * B.submatrix e e = fromBlocks (diagonal fun _ => a)
        (Matrix.of fun _ l => c l) 0
        (Matrix.of fun l l' => a * B l.succ l'.succ - c l * c l') := by
      rw [hBb]
      simp only [L, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero]
      congr 1
      · ext l x
        rw [Matrix.add_apply, diagonal_mul, Matrix.mul_apply, Fin.sum_univ_one,
          Subsingleton.elim x 0]
        simp only [of_apply, diagonal_apply_eq, Matrix.zero_apply]
        ring
      · ext l l'
        rw [Matrix.add_apply, diagonal_mul, Matrix.mul_apply, Fin.sum_univ_one]
        simp only [of_apply, submatrix_apply]
        ring
    have hLBL : L * B.submatrix e e * Lᵀ = G := by
      rw [hLB]
      simp only [L, G, fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
        diagonal_transpose, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add]
      congr 1
      · ext x l
        rw [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.zero_apply,
          Subsingleton.elim x 0]
        simp only [transpose_apply, of_apply]
        ring
      · ext l l'
        rw [mul_diagonal]
        simp only [C, of_apply]
        ring
    have hLd : L.det = a ^ n := by
      simp only [L, det_fromBlocks_zero₁₂, det_one, one_mul, det_diagonal, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hGd : G.det = a * C.det := by
      simp only [G, det_fromBlocks_zero₁₂, det_diagonal, Fin.prod_univ_one]
    have hrel : a * C.det = a ^ n * A.det * a ^ n := by
      rw [← hGd, ← hLBL, det_mul, det_mul, det_transpose, det_submatrix_equiv_self, hLd, hBd]
    have hCd : ¬ (p : ℤ) ∣ C.det := by
      intro h
      have : (p : ℤ) ∣ a ^ n * A.det * a ^ n := hrel ▸ h.mul_left a
      have na : ¬ (p : ℤ) ∣ a ^ n := fun d => ha (pp.dvd_of_dvd_pow d)
      rcases pp.dvd_or_dvd this with x | x
      · rcases pp.dvd_or_dvd x with y | y
        · exact na y
        · exact hdet y
      · exact na x
    obtain ⟨d', hd', hCc⟩ := ih C hC hCd
    let dd : Fin 1 ⊕ Fin n → ℤ := Sum.elim (fun _ => a) d'
    let d : Fin (n + 1) → ℤ := dd ∘ e.symm
    have hBG : IsCongr (toQ (B.submatrix e e)) (toQ G) := by
      refine isCongr_of_det (Equiv.refl _) _ _ (toQ L) ?_ ?_
      · rw [← hLBL]
        simp only [toQ, Matrix.map_mul, ← transpose_map]
      · rw [toQdet, hGd]
        have : C.det ≠ 0 := fun e => hCd (e ▸ dvd_zero _)
        exact_mod_cast mul_ne_zero a0 this
    have hG : toQ G = fromBlocks (diagonal fun _ : Fin 1 => (a : ℚ)) 0 0 (toQ C) := by
      simp only [toQ, G, fromBlocks_map, Matrix.map_zero _ (map_zero _),
        diagonal_map (map_zero (Int.castRingHom ℚ))]
      rfl
    have hD : (diagonal fun i => (d i : ℚ)).submatrix e e =
        fromBlocks (diagonal fun _ : Fin 1 => (a : ℚ)) 0 0 (diagonal fun i => (d' i : ℚ)) := by
      rw [submatrix_diagonal_equiv, fromBlocks_diagonal]
      congr 1
      funext x
      rcases x with x | x <;> simp [d, dd]
    have hfin : IsCongr (toQ G) ((diagonal fun i => (d i : ℚ)).submatrix e e) := by
      rw [hG, hD]
      exact isCongr_fromBlocks (isCongr_refl _) hCc
    refine ⟨d, fun i => ?_, ?_⟩
    · change ¬ (p : ℤ) ∣ dd (e.symm i)
      rcases e.symm i with x | x
      · exact ha
      · exact hd' x
    · exact (((hAB.trans (isCongr_reindex (toQ B) e)).trans hBG).trans hfin).trans
        (isCongr_reindex _ e).symm

/-- `p` odd, `p ∤ det A`: every rational diagonalisation of `A` has `hasse p = 1`. -/
theorem hasse_eq_one_of_not_dvd_det {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.IsSymm) (hdet : ¬ (p : ℤ) ∣ A.det) {e : Fin n → ℚ}
    (h : IsCongr (toQ A) (diagonal e)) : hasse p hp e = 1 := by
  obtain ⟨d, hd, hc⟩ := odd_prime_diagonalizes hp h2 n A hA hdet
  have d0 : ∀ i, (d i : ℚ) ≠ 0 := by
    intro i h0
    have : d i = 0 := by exact_mod_cast h0
    exact hd i (this ▸ dvd_zero _)
  rw [← hasse_congr_eq hp d0 (hc.symm.trans h), ← hasseN_prime hp]
  exact Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
    hsym_unit h2 (fun _ => hd i) (fun _ => hd j)

/-! ## 3. Positive-definite helpers -/

def PosQ {α : Type*} [Fintype α] (F : Matrix α α ℚ) : Prop := ∀ v : α → ℚ, v ≠ 0 → 0 < v ⬝ᵥ (F *ᵥ v)

lemma posQ_diagonal {α : Type*} [Fintype α] [DecidableEq α] {d : α → ℚ} (hd : ∀ i, 0 < d i) :
    PosQ (diagonal d) := by
  intro v hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have e : v ⬝ᵥ (diagonal d *ᵥ v) = ∑ i, d i * (v i * v i) :=
    Finset.sum_congr rfl fun k _ => by rw [mulVec_diagonal]; ring
  rw [e]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hd k).le (mul_self_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hd i) (mul_self_pos.mpr hi)⟩

lemma PosQ.congr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {F : Matrix α α ℚ} {G : Matrix β β ℚ} (hF : PosQ F) (h : IsCongr F G) : PosQ G := by
  obtain ⟨P, R, hPR, _, hP⟩ := h
  intro v hv
  have hne : Pᵀ *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    have : Rᵀ *ᵥ (Pᵀ *ᵥ v) = v := by
      rw [mulVec_mulVec, ← transpose_mul, hPR, transpose_one, one_mulVec]
    rw [← this, h0, mulVec_zero]
  have e : v ⬝ᵥ (G *ᵥ v) = (Pᵀ *ᵥ v) ⬝ᵥ (F *ᵥ (Pᵀ *ᵥ v)) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, ← mulVec_transpose]
  rw [e]
  exact hF _ hne

lemma PosQ.submatrix {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {F : Matrix α α ℚ} (hF : PosQ F) (f : β → α) (hf : Function.Injective f) :
    PosQ (F.submatrix f f) := by
  intro v hv
  let E : Matrix α β ℚ := (1 : Matrix α α ℚ).submatrix id f
  have hE : Eᵀ * E = 1 := by
    ext i j
    simp [E, Matrix.mul_apply, Matrix.one_apply, hf.eq_iff]
  have hsub : F.submatrix f f = Eᵀ * F * E := by
    ext i j
    simp [E, Matrix.mul_apply, Matrix.one_apply]
  have hne : E *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    have : Eᵀ *ᵥ (E *ᵥ v) = v := by rw [mulVec_mulVec, hE, one_mulVec]
    rw [← this, h0, mulVec_zero]
  have e : v ⬝ᵥ (F.submatrix f f *ᵥ v) = (E *ᵥ v) ⬝ᵥ (F *ᵥ (E *ᵥ v)) := by
    rw [hsub, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
  rw [e]
  exact hF _ hne

lemma PosQ.det_ne_zero {α : Type*} [Fintype α] [DecidableEq α] {F : Matrix α α ℚ} (hF : PosQ F) :
    F.det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have := hF v hv
  rw [h0, dotProduct_zero] at this
  exact lt_irrefl _ this

lemma PosQ.leadingMinor_ne_zero {n : ℕ} {F : Matrix (Fin n) (Fin n) ℚ} (hF : PosQ F) :
    ∀ k ≤ n, leadingMinor F k ≠ 0 := by
  intro k hk
  rw [leadingMinor, dif_pos hk]
  exact (hF.submatrix _ (Fin.castLE_injective hk)).det_ne_zero

theorem hasse_cons_one {p : ℕ} (hp : p.Prime) {n : ℕ} (d : Fin n → ℚ) (hd : ∀ i, d i ≠ 0) :
    hasse p hp (Fin.cons 1 d : Fin (n + 1) → ℚ) = hasse p hp d := by
  have h : ∀ i, (Fin.cons 1 d : Fin (n + 1) → ℚ) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact one_ne_zero
    · exact hd i
  rw [hasse_cons hp _ h]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [hilbertSym_one_left hp (Finset.prod_ne_zero_iff.mpr fun i _ => hd i), one_mul]

end HilbertWitt
end ConwayLattice

#print axioms ConwayLattice.HilbertWitt.hsym_prime
#print axioms ConwayLattice.HilbertWitt.hsym_symm
#print axioms ConwayLattice.HilbertWitt.hsym_mul_left
#print axioms ConwayLattice.HilbertWitt.hsym_one_left
#print axioms ConwayLattice.HilbertWitt.hilbertInf_symm
#print axioms ConwayLattice.HilbertWitt.hilbertInf_mul_left
#print axioms ConwayLattice.HilbertWitt.hsym_unit
#print axioms ConwayLattice.HilbertWitt.hsym_intRep
#print axioms ConwayLattice.HilbertWitt.intRep_neg_iff
#print axioms ConwayLattice.HilbertWitt.hilbert_reciprocity
#print axioms ConwayLattice.HilbertWitt.hasseN_prime
#print axioms ConwayLattice.HilbertWitt.hasse_reciprocity_pos
#print axioms ConwayLattice.HilbertWitt.odd_prime_diagonalizes
#print axioms ConwayLattice.HilbertWitt.hasse_eq_one_of_not_dvd_det
#print axioms ConwayLattice.HilbertWitt.posQ_diagonal
#print axioms ConwayLattice.HilbertWitt.PosQ.congr
#print axioms ConwayLattice.HilbertWitt.PosQ.submatrix
#print axioms ConwayLattice.HilbertWitt.PosQ.det_ne_zero
#print axioms ConwayLattice.HilbertWitt.PosQ.leadingMinor_ne_zero
#print axioms ConwayLattice.HilbertWitt.hasse_cons_one
