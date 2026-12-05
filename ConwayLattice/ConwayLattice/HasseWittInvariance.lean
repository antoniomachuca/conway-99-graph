/-
  Wave 6, Track 2, Layer 2B.

  * Steinberg relation `(a, 1-a)_p = 1` for the explicit-formula Hilbert symbol of Layer 2A.
  * Invariance of the symbol under binary diagonal congruence.
  * Witt's chain-equivalence theorem over `ℚ` and invariance of `hasse p` under rational
    congruence of nondegenerate diagonal forms.
-/
import ConwayLattice.BareissTelescoping
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Logic.Relation

namespace ConwayLattice
namespace HilbertWitt

open Matrix ConwayLattice.MsSHasseW15

/-! ## 1. Steinberg relation -/

/-- `hil2` on residues mod 8. -/
private def h8 (a b : ZMod 8) : ℤ := if (a = 3 ∨ a = 7) ∧ (b = 3 ∨ b = 7) then -1 else 1

private def o8 (a : ZMod 8) : Prop := a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7

private instance : DecidablePred o8 := fun a => by unfold o8; infer_instance

private lemma res8 {u : ℤ} (hu : Odd u) :
    o8 (u : ZMod 8) ∧ (((u : ZMod 8) = 3 ∨ (u : ZMod 8) = 7) ↔ u % 4 = 3) := by
  obtain ⟨m, hm⟩ := hu
  have h : (u : ZMod 8) = ((u % 8 : ℤ) : ZMod 8) := (ZMod.intCast_mod u 8).symm
  have hr : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  have h4 : u % 4 = (u % 8) % 4 := by omega
  unfold o8
  rw [h, h4]
  rcases hr with e | e | e | e <;> rw [e] <;> decide

private lemma hil2_eq_h8 {u v : ℤ} (hu : Odd u) (hv : Odd v) :
    hil2 u v = h8 (u : ZMod 8) (v : ZMod 8) := by
  unfold hil2 h8
  exact if_congr (and_congr (res8 hu).2.symm (res8 hv).2.symm) rfl rfl

private lemma two_x1 : ∀ x y : ZMod 8, o8 x → o8 y →
    h8 (x * (y + 2 * x)) (y * (y + 2 * x)) * ZMod.χ₈ (y * (y + 2 * x)) = 1 := by
  unfold o8 h8; decide +kernel

private lemma two_x2 : ∀ x y : ZMod 8, o8 x → o8 y →
    h8 (x * (y + 4 * x)) (y * (y + 4 * x)) * ZMod.χ₈ (y * (y + 4 * x)) ^ 2 = 1 := by
  unfold o8 h8; decide +kernel

private lemma two_x3 : ∀ x y : ZMod 8, o8 x → o8 y →
    h8 (x * y) (y * y) = 1 ∧ ZMod.χ₈ (y * y) = 1 := by
  unfold o8 h8; decide +kernel

private lemma two_z1 : ∀ x w : ZMod 8, o8 x → o8 w →
    h8 (x * w) ((2 * w - x) * w) * (ZMod.χ₈ ((2 * w - x) * w) * ZMod.χ₈ (x * w)) = 1 := by
  unfold o8 h8; decide +kernel

private lemma two_z2 : ∀ x w : ZMod 8, o8 x → o8 w →
    h8 (x * w) ((4 * w - x) * w) * (ZMod.χ₈ ((4 * w - x) * w) * ZMod.χ₈ (x * w)) ^ 2 = 1 := by
  unfold o8 h8; decide +kernel

private lemma two_z3 : ∀ x w : ZMod 8, o8 x → o8 w →
    h8 (x * w) (-x * w) = 1 ∧ ZMod.χ₈ (-x * w) * ZMod.χ₈ (x * w) = 1 := by
  unfold o8 h8; decide +kernel

private lemma eight_zero (k : ℕ) : (2 : ZMod 8) ^ (k + 3) = 0 := by
  rw [pow_add, show (2 : ZMod 8) ^ 3 = 0 by decide, mul_zero]

variable {p : ℕ} (hp : p.Prime)

private lemma not_dvd_mul' (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    ¬ (p : ℤ) ∣ a * b := fun h => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim ha hb

/-- Case `p ∣ x`. -/
private lemma steinberg_dvd_left {x y : ℤ} (hx : x ≠ 0) (hpx : (p : ℤ) ∣ x)
    (hpy : ¬ (p : ℤ) ∣ y) : hilInt p hp (x * (x + y)) (y * (x + y)) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpz : ¬ (p : ℤ) ∣ x + y := fun h => hpy ((dvd_add_right hpx).mp h)
  obtain ⟨α, x', hx', e⟩ := exists_pow_mul hp hx
  have hα : α ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at e
    exact hx' (e ▸ hpx)
  have e1 : x * (x + y) = (p : ℤ) ^ α * (x' * (x + y)) := by rw [← mul_assoc, ← e]
  have e2 : y * (x + y) = (p : ℤ) ^ 0 * (y * (x + y)) := by rw [pow_zero, one_mul]
  have hu := not_dvd_mul' hp hx' hpz
  have hv := not_dvd_mul' hp hpy hpz
  have key : hilInt p hp (x * (x + y)) (y * (x + y)) =
      serreSym p α (x' * (x + y)) 0 (y * (x + y)) := by
    rw [← hilInt_decomp hp α 0 hu hv, ← e1, ← e2]
  rw [key]
  by_cases h2 : p = 2
  · subst h2
    have ou := odd_of_not_two_dvd hu
    have ov := odd_of_not_two_dvd hv
    have ox := (res8 (odd_of_not_two_dvd hx')).1
    have oy := (res8 (odd_of_not_two_dvd hpy)).1
    have hz : ((x + y : ℤ) : ZMod 8) = (y : ZMod 8) + 2 ^ α * (x' : ZMod 8) := by
      rw [e]; push_cast; ring
    rw [serreSym_two ou ov, hil2_eq_h8 ou ov, pow_zero, mul_one]
    simp only [Int.cast_mul, hz]
    match α, hα with
    | 1, _ => rw [pow_one, pow_one]; exact two_x1 _ _ ox oy
    | 2, _ => rw [show (2 : ZMod 8) ^ 2 = 4 by decide]; exact two_x2 _ _ ox oy
    | k + 3, _ =>
      rw [eight_zero, zero_mul, add_zero, (two_x3 _ _ ox oy).1, (two_x3 _ _ ox oy).2, one_pow,
        mul_one]
  · have hx0 : (x : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hpx
    have hy0 : (y : ZMod p) ≠ 0 := fun h => hpy ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h)
    have hL : legendreSym p (y * (x + y)) = 1 := by
      have : legendreSym p (y * (x + y)) = legendreSym p (y ^ 2) := by
        unfold legendreSym
        congr 1
        push_cast
        rw [hx0]; ring
      rw [this, legendreSym.sq_one' p hy0]
    rw [serreSym_odd h2, hL, Nat.mul_zero, Nat.zero_mul, pow_zero, pow_zero, one_pow, one_mul,
      one_mul]

/-- Case `p ∣ x + y`, `p ∤ x`. -/
private lemma steinberg_dvd_sum {x y : ℤ} (hpx : ¬ (p : ℤ) ∣ x) (hpy : ¬ (p : ℤ) ∣ y)
    (hz : x + y ≠ 0) (hpz : (p : ℤ) ∣ x + y) :
    hilInt p hp (x * (x + y)) (y * (x + y)) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨γ, w, hw, e⟩ := exists_pow_mul hp hz
  have hγ : γ ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at e
    exact hw (e ▸ hpz)
  have e1 : x * (x + y) = (p : ℤ) ^ γ * (x * w) := by rw [e]; ring
  have e2 : y * (x + y) = (p : ℤ) ^ γ * (y * w) := by rw [e]; ring
  have hu := not_dvd_mul' hp hpx hw
  have hv := not_dvd_mul' hp hpy hw
  have key : hilInt p hp (x * (x + y)) (y * (x + y)) = serreSym p γ (x * w) γ (y * w) := by
    rw [← hilInt_decomp hp γ γ hu hv, ← e1, ← e2]
  rw [key]
  by_cases h2 : p = 2
  · subst h2
    have ou := odd_of_not_two_dvd hu
    have ov := odd_of_not_two_dvd hv
    have ox := (res8 (odd_of_not_two_dvd hpx)).1
    have ow := (res8 (odd_of_not_two_dvd hw)).1
    have hy : (y : ZMod 8) = 2 ^ γ * (w : ZMod 8) - (x : ZMod 8) := by
      have : y = 2 ^ γ * w - x := by
        have e' : x + y = 2 ^ γ * w := by exact_mod_cast e
        omega
      rw [this]; push_cast; ring
    rw [serreSym_two ou ov, hil2_eq_h8 ou ov, mul_assoc, ← mul_pow]
    simp only [Int.cast_mul, hy]
    match γ, hγ with
    | 1, _ => rw [pow_one, pow_one]; exact two_z1 _ _ ox ow
    | 2, _ => rw [show (2 : ZMod 8) ^ 2 = 4 by decide]; exact two_z2 _ _ ox ow
    | k + 3, _ =>
      rw [eight_zero, zero_mul, zero_sub, (two_z3 _ _ ox ow).1, (two_z3 _ _ ox ow).2, one_pow,
        mul_one]
  · have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
    have hy0 : (y : ZMod p) ≠ 0 := fun h => hpy ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h)
    have hxy : (x : ZMod p) = -(y : ZMod p) := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y) p).mpr hpz
      rw [Int.cast_add] at this
      exact eq_neg_of_add_eq_zero_left this
    have hL : legendreSym p (x * y) = (-1) ^ ((p - 1) / 2) := by
      have h1 : legendreSym p (x * y) = legendreSym p ((-1) * y ^ 2) := by
        unfold legendreSym
        congr 1
        push_cast
        rw [hxy]; ring
      rw [h1, legendreSym.mul, legendreSym.sq_one' p hy0, mul_one, legendreSym.at_neg_one h2,
        ZMod.χ₄_eq_neg_one_pow hodd]
      congr 1; omega
    have hww : legendreSym p w * legendreSym p w = 1 := by
      rcases legendre_unit hw with h | h <;> rw [h] <;> rfl
    have hprod : legendreSym p (x * w) * legendreSym p (y * w) = (-1) ^ ((p - 1) / 2) := by
      rw [legendreSym.mul, legendreSym.mul, mul_mul_mul_comm, hww, mul_one, ← legendreSym.mul, hL]
    rw [serreSym_odd h2, mul_assoc, ← mul_pow, hprod,
      ← pow_mul, ← pow_add]
    refine Even.neg_one_pow ?_
    have : γ * γ * ((p - 1) / 2) + (p - 1) / 2 * γ = γ * (γ + 1) * ((p - 1) / 2) := by ring
    rw [this]
    exact (Nat.even_mul_succ_self γ).mul_right _

private lemma steinberg_int {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : x + y ≠ 0)
    (hc : IsCoprime x y) : hilInt p hp (x * (x + y)) (y * (x + y)) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpu : ¬ IsUnit (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).not_isUnit
  by_cases hpx : (p : ℤ) ∣ x
  · exact steinberg_dvd_left hp hx hpx fun hpy => hpu (hc.isUnit_of_dvd' hpx hpy)
  by_cases hpy : (p : ℤ) ∣ y
  · rw [hilInt_comm, add_comm x y]
    exact steinberg_dvd_left hp hy hpy hpx
  by_cases hpz : (p : ℤ) ∣ x + y
  · exact steinberg_dvd_sum hp hpx hpy hz hpz
  have h2 : p ≠ 2 := by
    intro h2
    subst h2
    have a : ¬ (2 : ℤ) ∣ x := by exact_mod_cast hpx
    have b : ¬ (2 : ℤ) ∣ y := by exact_mod_cast hpy
    have c : ¬ (2 : ℤ) ∣ x + y := by exact_mod_cast hpz
    omega
  have hu := not_dvd_mul' hp hpx hpz
  have hv := not_dvd_mul' hp hpy hpz
  have key : hilInt p hp (x * (x + y)) (y * (x + y)) =
      serreSym p 0 (x * (x + y)) 0 (y * (x + y)) := by
    rw [← hilInt_decomp hp 0 0 hu hv, pow_zero, one_mul, one_mul]
  rw [key, serreSym_odd h2, Nat.mul_zero, Nat.zero_mul, pow_zero, pow_zero, pow_zero, one_mul,
    one_mul]

/-- **Steinberg relation.** -/
theorem hilbertSym_one_sub {a : ℚ} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    hilbertSym p hp a (1 - a) = 1 := by
  obtain ⟨x, hxd⟩ : ∃ x : ℤ, x = a.num := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y : ℤ, y = (a.den : ℤ) - a.num := ⟨_, rfl⟩
  have hden : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have hxy : x + y = (a.den : ℤ) := by omega
  have hx : x ≠ 0 := by rw [hxd]; exact Rat.num_ne_zero.mpr h0
  have hz : x + y ≠ 0 := by rw [hxy]; exact_mod_cast a.den_nz
  have hy : y ≠ 0 := by
    intro e
    apply h1
    have : a.num = (a.den : ℤ) := by omega
    rw [← Rat.num_div_den a, this, Int.cast_natCast, div_self hden]
  have hc : IsCoprime x y := by
    have h : IsCoprime x (a.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, hxd]
      exact a.reduced
    have := h.add_mul_left_right (-1)
    rwa [mul_neg_one, ← sub_eq_add_neg, hxd, ← hyd, ← hxd] at this
  have ha : a = ((x * (x + y) : ℤ) : ℚ) * ((a.den : ℚ)⁻¹) ^ 2 := by
    rw [hxy, hxd]
    conv_lhs => rw [← Rat.num_div_den a]
    push_cast; field_simp
  have hb : 1 - a = ((y * (x + y) : ℤ) : ℚ) * ((a.den : ℚ)⁻¹) ^ 2 := by
    rw [hxy, hyd]
    conv_lhs => rw [← Rat.num_div_den a]
    push_cast; field_simp
  rw [hilbertSym_eq_hilInt hp ha hb (mul_ne_zero hx hz) (mul_ne_zero hy hz) (inv_ne_zero hden)
    (inv_ne_zero hden)]
  exact steinberg_int hp hx hy hz hc

/-! ## 2. Binary forms -/

/-- If `⟨a, b⟩` represents `c ≠ 0` then `(a, b)_p = (c, abc)_p`. -/
theorem hilbertSym_eq_of_represents {a b c x y : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * x ^ 2 + b * y ^ 2 = c) : hilbertSym p hp a b = hilbertSym p hp c (a * b * c) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  by_cases hx : x = 0
  · have e : c = b * y ^ 2 := by rw [← h, hx]; ring
    have hy : y ≠ 0 := by
      intro e0; apply hc; rw [e, e0]; ring
    have e2 : a * b * c = a * (b * y) ^ 2 := by rw [e]; ring
    rw [e2, hilbertSym_mul_sq_right hp hc ha (mul_ne_zero hb hy), e,
      hilbertSym_mul_sq_left hp hb ha hy, hilbertSym_symm]
  by_cases hy : y = 0
  · have e : c = a * x ^ 2 := by rw [← h, hy]; ring
    have e2 : a * b * c = b * (a * x) ^ 2 := by rw [e]; ring
    rw [e2, hilbertSym_mul_sq_right hp hc hb (mul_ne_zero ha hx), e,
      hilbertSym_mul_sq_left hp ha hb hx]
  have hs0 : a * x ^ 2 / c ≠ 0 := div_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hx)) hc
  have h1s : 1 - a * x ^ 2 / c = b * y ^ 2 / c := by
    rw [eq_div_iff hc, sub_mul, one_mul, div_mul_cancel₀ _ hc, ← h]; ring
  have hs1 : a * x ^ 2 / c ≠ 1 := by
    intro e
    rw [e, sub_self] at h1s
    exact div_ne_zero (mul_ne_zero hb (pow_ne_zero 2 hy)) hc h1s.symm
  have st := hilbertSym_one_sub hp hs0 hs1
  have e1 : a * x ^ 2 / c = a * c * (x / c) ^ 2 := by field_simp
  have e2 : b * y ^ 2 / c = b * c * (y / c) ^ 2 := by field_simp
  have hac := mul_ne_zero ha hc
  have hbc := mul_ne_zero hb hc
  have hbq : b * c * (y / c) ^ 2 ≠ 0 := mul_ne_zero hbc (pow_ne_zero 2 (div_ne_zero hy hc))
  rw [h1s, e1, e2, hilbertSym_mul_sq_left hp hac hbq (div_ne_zero hx hc),
    hilbertSym_mul_sq_right hp hac hbc (div_ne_zero hy hc),
    hilbertSym_mul_left hp ha hc hbc, hilbertSym_mul_right hp hb hc ha,
    hilbertSym_mul_right hp hb hc hc, hilbertSym_self hp hc] at st
  have m1 : (-1 : ℚ) ≠ 0 := by norm_num
  rw [hilbertSym_mul_right hp hab hc hc, hilbertSym_mul_right hp ha hb hc, hilbertSym_self hp hc,
    hilbertSym_symm hp c a, hilbertSym_symm hp c b]
  rw [hilbertSym_symm hp c b] at st
  rcases hilbertSym_eq_one_or_neg_one hp ha hb with q | q <;>
    rcases hilbertSym_eq_one_or_neg_one hp ha hc with r | r <;>
    rcases hilbertSym_eq_one_or_neg_one hp hb hc with s | s <;>
    rcases hilbertSym_eq_one_or_neg_one hp hc m1 with t | t <;>
    rw [q, r, s, t] at st <;> rw [q, r, s, t] <;> revert st <;> decide

/-- Entries and determinant class under congruence of diagonal forms. -/
theorem diag_congr_prod {n : ℕ} {d e : Fin n → ℚ} (hd : ∀ i, d i ≠ 0)
    (h : IsCongr (diagonal d) (diagonal e)) :
    (∀ i, e i ≠ 0) ∧ ∃ t : ℚ, t ≠ 0 ∧ ∏ i, e i = t ^ 2 * ∏ i, d i := by
  obtain ⟨P, R, hPR, _, hP⟩ := h
  have ht : P.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hPR
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  have hdet : ∏ i, e i = P.det ^ 2 * ∏ i, d i := by
    have := congrArg Matrix.det hP
    rw [det_mul, det_mul, det_transpose, det_diagonal, det_diagonal] at this
    rw [← this]; ring
  refine ⟨fun i => ?_, _, ht, hdet⟩
  have : ∏ i, e i ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero 2 ht) (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  exact Finset.prod_ne_zero_iff.mp this i (Finset.mem_univ i)

/-- **Binary invariance.** -/
theorem hilbertSym_congr_two {a b c d : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsCongr (diagonal ![a, b]) (diagonal ![c, d])) :
    hilbertSym p hp a b = hilbertSym p hp c d := by
  have hab : ∀ i, ![a, b] i ≠ 0 := by
    intro i; fin_cases i
    · exact ha
    · exact hb
  obtain ⟨hcd, t, ht, hprod⟩ := diag_congr_prod hab h
  have hc : c ≠ 0 := hcd 0
  have hd : d ≠ 0 := hcd 1
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hprod
  obtain ⟨P, _, _, _, hP⟩ := h
  have h00 : a * P 0 0 ^ 2 + b * P 0 1 ^ 2 = c := by
    have := congrFun (congrFun hP 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at this
    simp only [mul_diagonal, transpose_apply, diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one] at this
    rw [← this]; ring
  have e : a * b * c = d * (c / t) ^ 2 := by
    field_simp
    linear_combination (-1 : ℚ) * hprod
  rw [hilbertSym_eq_of_represents hp ha hb hc h00, e,
    hilbertSym_mul_sq_right hp hc hd (div_ne_zero hc ht)]

/-! ## 3. Removing one entry from `hasse` -/

theorem hasse_removeNth : ∀ {n : ℕ} (d : Fin (n + 1) → ℚ), (∀ i, d i ≠ 0) → ∀ i : Fin (n + 1),
    hasse p hp d = hilbertSym p hp (d i) (∏ j, d (i.succAbove j)) *
      hasse p hp (fun j => d (i.succAbove j)) := by
  intro n
  induction n with
  | zero =>
    intro d hd i
    rw [Subsingleton.elim (α := Fin 1) i 0, hasse_cons hp d hd]
    simp only [Fin.succAbove_zero]
  | succ n ih =>
    intro d hd i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hasse_cons hp d hd]
      simp only [Fin.succAbove_zero]
    · have hd' : ∀ j : Fin (n + 1), d j.succ ≠ 0 := fun j => hd _
      have hs : ∀ j : Fin (n + 1), d (i.succ.succAbove j) ≠ 0 := fun j => hd _
      have h0 : d (i.succ.succAbove 0) = d 0 := by rw [Fin.succ_succAbove_zero]
      have ht : (fun j : Fin n => d (i.succ.succAbove j.succ)) =
          fun j : Fin n => d (i.succAbove j).succ := by
        funext j; rw [Fin.succ_succAbove_succ]
      have hR : (∏ j : Fin n, d (i.succAbove j).succ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => hd _
      rw [hasse_cons hp d hd, ih (fun j => d j.succ) hd' i, hasse_cons hp _ hs, h0,
        Fin.prod_univ_succAbove (fun j : Fin (n + 1) => d j.succ) i,
        Fin.prod_univ_succ (fun j : Fin (n + 1) => d (i.succ.succAbove j)), h0]
      simp only [ht]
      rw [hilbertSym_mul_right hp (hd _) hR (hd 0), hilbertSym_mul_right hp (hd 0) hR (hd _),
        hilbertSym_symm hp (d i.succ) (d 0)]
      ring

/-! ## 4. Witt chain equivalence -/

/-- Elementary moves: square scalings of the entries, or a change of two entries realised by a
    binary congruence (this includes transpositions). -/
inductive Step {n : ℕ} : (Fin n → ℚ) → (Fin n → ℚ) → Prop
  | sq (d c : Fin n → ℚ) (hc : ∀ i, c i ≠ 0) : Step d (fun i => c i ^ 2 * d i)
  | two (d f : Fin n → ℚ) (i k : Fin n) (hik : i ≠ k) (hrest : ∀ j, j ≠ i → j ≠ k → f j = d j)
      (h : IsCongr (diagonal ![d i, d k]) (diagonal ![f i, f k])) : Step d f

def ChainEquiv {n : ℕ} : (Fin n → ℚ) → (Fin n → ℚ) → Prop := Relation.ReflTransGen Step

lemma isCongr_fromBlocks {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A A' : Matrix α α ℚ} {C C' : Matrix β β ℚ} (h1 : IsCongr A A') (h2 : IsCongr C C') :
    IsCongr (fromBlocks A 0 0 C) (fromBlocks A' 0 0 C') := by
  obtain ⟨P, R, hPR, hRP, hP⟩ := h1
  obtain ⟨Q, S, hQS, hSQ, hQ⟩ := h2
  refine ⟨fromBlocks P 0 0 Q, fromBlocks R 0 0 S, ?_, ?_, ?_⟩
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hPR,
      hQS, fromBlocks_one]
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hRP,
      hSQ, fromBlocks_one]
  · simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, hP, hQ]

lemma Step.isCongr {n : ℕ} {d f : Fin n → ℚ} (h : Step d f) :
    IsCongr (diagonal d) (diagonal f) := by
  cases h with
  | sq c hc => exact isCongr_diagonal_sq d c hc
  | two _ i k hik hrest h =>
    let ι : Fin 2 ⊕ {j : Fin n // ¬ (j = i ∨ j = k)} → Fin n := Sum.elim ![i, k] Subtype.val
    have hι : Function.Bijective ι := by
      constructor
      · rintro (a | a) (b | b) hab
        · fin_cases a <;> fin_cases b <;> simp_all [ι, eq_comm]
        · exact absurd (show b.1 = i ∨ b.1 = k by
            have : ![i, k] a = b.1 := hab
            rw [← this]; fin_cases a <;> simp) b.2
        · exact absurd (show a.1 = i ∨ a.1 = k by
            have : a.1 = ![i, k] b := hab
            rw [this]; fin_cases b <;> simp) a.2
        · exact congrArg Sum.inr (Subtype.ext hab)
      · intro j
        by_cases hj : j = i ∨ j = k
        · rcases hj with e | e
          · exact ⟨Sum.inl 0, e.symm⟩
          · exact ⟨Sum.inl 1, e.symm⟩
        · exact ⟨Sum.inr ⟨j, hj⟩, rfl⟩
    let e := Equiv.ofBijective ι hι
    have hsplit : ∀ g : Fin n → ℚ, (diagonal g).submatrix e e =
        fromBlocks (diagonal ![g i, g k]) 0 0
          (diagonal fun j : {j : Fin n // ¬ (j = i ∨ j = k)} => g j.1) := by
      intro g
      rw [submatrix_diagonal_equiv, fromBlocks_diagonal]
      congr 1
      funext x
      rcases x with a | a
      · fin_cases a <;> rfl
      · rfl
    have hr : (fun j : {j : Fin n // ¬ (j = i ∨ j = k)} => f j.1) = fun j => d j.1 := by
      funext j
      exact hrest j.1 (fun h => j.2 (Or.inl h)) (fun h => j.2 (Or.inr h))
    have mid : IsCongr ((diagonal d).submatrix e e) ((diagonal f).submatrix e e) := by
      rw [hsplit d, hsplit f, hr]
      exact isCongr_fromBlocks h (isCongr_refl _)
    exact ((isCongr_reindex (diagonal d) e).trans mid).trans
      (isCongr_reindex (diagonal f) e).symm

lemma Step.ne_zero {n : ℕ} {d f : Fin n → ℚ} (h : Step d f) (hd : ∀ i, d i ≠ 0) :
    ∀ i, f i ≠ 0 :=
  (diag_congr_prod hd h.isCongr).1

lemma ChainEquiv.isCongr {n : ℕ} {d f : Fin n → ℚ} (h : ChainEquiv d f) :
    IsCongr (diagonal d) (diagonal f) := by
  induction h with
  | refl => exact isCongr_refl _
  | tail _ s ih => exact ih.trans s.isCongr

lemma Step.hasse_eq {n : ℕ} {d f : Fin n → ℚ} (h : Step d f) (hd : ∀ i, d i ≠ 0) :
    hasse p hp d = hasse p hp f := by
  have hf := h.ne_zero hd
  cases h with
  | sq c hc =>
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    dsimp only
    rw [mul_comm (c i ^ 2), mul_comm (c j ^ 2),
      hilbertSym_mul_sq_left hp (hd i) (mul_ne_zero (hd j) (pow_ne_zero 2 (hc j))) (hc i),
      hilbertSym_mul_sq_right hp (hd i) (hd j) (hc j)]
  | two _ i k hik hrest h =>
    match n, d, f, i, k, hik, hrest, h, hd, hf with
    | 0, _, _, i, _, _, _, _, _, _ => exact i.elim0
    | 1, _, _, i, k, hik, _, _, _, _ => exact absurd (Subsingleton.elim i k) hik
    | m + 2, d, f, i, k, hik, hrest, h, hd, hf =>
      obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hik.symm
      have key : ∀ g : Fin (m + 2) → ℚ, (∀ j, g j ≠ 0) → hasse p hp g =
          hilbertSym p hp (g i) (g k) *
            hilbertSym p hp (g i * g k) (∏ j, g (i.succAbove (k'.succAbove j))) *
            hasse p hp (fun j => g (i.succAbove (k'.succAbove j))) := by
        intro g hg
        have hR : (∏ j, g (i.succAbove (k'.succAbove j))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => hg _
        rw [hasse_removeNth hp g hg i,
          hasse_removeNth hp (fun j => g (i.succAbove j)) (fun j => hg _) k',
          Fin.prod_univ_succAbove (fun j => g (i.succAbove j)) k', hk',
          hilbertSym_mul_right hp (hg k) hR (hg i), hilbertSym_mul_left hp (hg i) (hg k) hR]
        ring
      have hr : (fun j => f (i.succAbove (k'.succAbove j))) =
          fun j => d (i.succAbove (k'.succAbove j)) := by
        funext j
        refine hrest _ (Fin.succAbove_ne _ _) fun e => ?_
        rw [← hk'] at e
        exact Fin.succAbove_ne k' j (Fin.succAbove_right_injective e)
      have hr' : ∀ j, f (i.succAbove (k'.succAbove j)) = d (i.succAbove (k'.succAbove j)) :=
        fun j => congrFun hr j
      have hdd : ∀ j, ![d i, d k] j ≠ 0 := by
        intro j; fin_cases j
        · exact hd i
        · exact hd k
      obtain ⟨_, t, ht, hprod⟩ := diag_congr_prod hdd h
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hprod
      have hR : (∏ j, d (i.succAbove (k'.succAbove j))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => hd _
      rw [key d hd, key f hf]
      simp only [hr']
      rw [hprod, mul_comm (t ^ 2),
        hilbertSym_mul_sq_left hp (mul_ne_zero (hd i) (hd k)) hR ht,
        hilbertSym_congr_two hp (hd i) (hd k) h]

lemma ChainEquiv.hasse_eq {n : ℕ} {d f : Fin n → ℚ} (h : ChainEquiv d f) (hd : ∀ i, d i ≠ 0) :
    hasse p hp d = hasse p hp f := by
  induction h with
  | refl => rfl
  | tail h s ih => exact ih.trans (s.hasse_eq hp (diag_congr_prod hd (ChainEquiv.isCongr h)).1)

/-- A represented value can be moved into a diagonal entry by a chain of moves. -/
private lemma chain_represents {n : ℕ} {c : ℚ} (hc : c ≠ 0) : ∀ (m : ℕ) (d x : Fin n → ℚ),
    (Finset.univ.filter fun j => x j ≠ 0).card = m → (∀ i, d i ≠ 0) →
    ∑ j, d j * x j ^ 2 = c → ∃ f, ChainEquiv d f ∧ ∃ i, f i = c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro d x hm hd hsum
    have hsupp : ∃ i, x i ≠ 0 := by
      by_contra h
      push Not at h
      apply hc
      rw [← hsum]
      exact Finset.sum_eq_zero fun j _ => by rw [h j]; ring
    obtain ⟨i, hi⟩ := hsupp
    by_cases htwo : ∃ k, k ≠ i ∧ x k ≠ 0
    · obtain ⟨k, hki, hk⟩ := htwo
      have hik : i ≠ k := hki.symm
      have hsplit : ∀ g g' : Fin n → ℚ, (∀ j, j ≠ i → j ≠ k → g j = g' j) →
          ∑ j, g j = ∑ j, g' j + (g i - g' i) + (g k - g' k) := by
        intro g g' h
        have : ∑ j, (g j - g' j) = (g i - g' i) + (g k - g' k) :=
          Fintype.sum_eq_add i k hik fun j hj => by rw [h j hj.1 hj.2, sub_self]
        rw [Finset.sum_sub_distrib] at this
        linear_combination this
      obtain ⟨s, hs⟩ : ∃ s, s = d i * x i ^ 2 + d k * x k ^ 2 := ⟨_, rfl⟩
      have hlt : ∀ x' : Fin n → ℚ, x' k = 0 → (∀ j, x' j ≠ 0 → x j ≠ 0) →
          (Finset.univ.filter fun j => x' j ≠ 0).card < m := by
        intro x' h0 hsub
        rw [← hm]
        refine Finset.card_lt_card ⟨fun j hj => ?_, fun h => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hsub j hj
        · have : k ∈ Finset.univ.filter fun j => x' j ≠ 0 := h (by simp [hk])
          simp [h0] at this
      by_cases hs0 : s = 0
      · let x' := Function.update (Function.update x i 0) k 0
        have hxi : x' i = 0 := by simp [x', hik]
        have hxk : x' k = 0 := by simp [x']
        have hxo : ∀ j, j ≠ i → j ≠ k → x' j = x j := by
          intro j h1 h2; simp [x', h1, h2]
        have hsum' : ∑ j, d j * x' j ^ 2 = c := by
          rw [hsplit (fun j => d j * x' j ^ 2) (fun j => d j * x j ^ 2)
            (fun j h1 h2 => by rw [hxo j h1 h2]), hsum, hxi, hxk]
          linear_combination (-1 : ℚ) * hs0 + hs
        refine ih _ (hlt x' hxk fun j hj => ?_) d x' rfl hd hsum'
        by_cases h1 : j = i
        · exact h1 ▸ hi
        by_cases h2 : j = k
        · exact h2 ▸ hk
        rwa [hxo j h1 h2] at hj
      · let f := Function.update (Function.update d i s) k (d i * d k * s)
        let x' := Function.update (Function.update x i 1) k 0
        have hfi : f i = s := by simp [f, hik]
        have hfk : f k = d i * d k * s := by simp [f]
        have hfo : ∀ j, j ≠ i → j ≠ k → f j = d j := by
          intro j h1 h2; simp [f, h1, h2]
        have hxi : x' i = 1 := by simp [x', hik]
        have hxk : x' k = 0 := by simp [x']
        have hxo : ∀ j, j ≠ i → j ≠ k → x' j = x j := by
          intro j h1 h2; simp [x', h1, h2]
        have hG : (diagonal ![s, d i * d k * s]).det ≠ 0 := by
          rw [det_diagonal, Fin.prod_univ_two]
          exact mul_ne_zero hs0 (mul_ne_zero (mul_ne_zero (hd i) (hd k)) hs0)
        have h2 : IsCongr (diagonal ![d i, d k]) (diagonal ![f i, f k]) := by
          rw [hfi, hfk]
          refine isCongr_of_det (Equiv.refl _) _ _
            !![x i, x k; -(d k * x k), d i * x i] ?_ hG
          ext a b
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          simp only [mul_diagonal, transpose_apply]
          fin_cases a <;> fin_cases b <;> simp [hs] <;> ring
        have step : Step d f := Step.two d f i k hik hfo h2
        have hsum' : ∑ j, f j * x' j ^ 2 = c := by
          rw [hsplit (fun j => f j * x' j ^ 2) (fun j => d j * x j ^ 2)
            (fun j h1 h2 => by rw [hfo j h1 h2, hxo j h1 h2]), hsum, hxi, hxk, hfi]
          linear_combination hs
        have hlt' := hlt x' hxk fun j hj => by
          by_cases h1 : j = i
          · exact h1 ▸ hi
          by_cases h2 : j = k
          · exact h2 ▸ hk
          rwa [hxo j h1 h2] at hj
        obtain ⟨g, hg, hgi⟩ := ih _ hlt' f x' rfl (step.ne_zero hd) hsum'
        exact ⟨g, Relation.ReflTransGen.head step hg, hgi⟩
    · push Not at htwo
      have hci : d i * x i ^ 2 = c := by
        rw [← hsum]
        refine (Fintype.sum_eq_single (f := fun j => d j * x j ^ 2) i fun j hj => ?_).symm
        show d j * x j ^ 2 = 0
        rw [htwo j hj]; ring
      let t : Fin n → ℚ := Function.update (fun _ => 1) i (x i)
      have ht : ∀ j, t j ≠ 0 := by
        intro j
        by_cases h : j = i
        · simp [t, h, hi]
        · simp [t, h]
      refine ⟨_, Relation.ReflTransGen.single (Step.sq d t ht), i, ?_⟩
      have : t i = x i := by simp [t]
      rw [this, mul_comm, hci]

/-- Transpositions are moves. -/
private lemma chain_swap {n : ℕ} (f : Fin n → ℚ) (i k : Fin n) :
    ChainEquiv f (f ∘ Equiv.swap i k) := by
  by_cases hik : i = k
  · subst hik
    have : f ∘ Equiv.swap i i = f := by funext j; simp
    rw [this]; exact Relation.ReflTransGen.refl
  refine Relation.ReflTransGen.single (Step.two _ _ i k hik (fun j h1 h2 => ?_) ?_)
  · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · have h := isCongr_reindex (diagonal ![f i, f k]) (Equiv.swap (0 : Fin 2) 1)
    have e : (diagonal ![f i, f k]).submatrix (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)
        = diagonal ![(f ∘ Equiv.swap i k) i, (f ∘ Equiv.swap i k) k] := by
      rw [submatrix_diagonal_equiv]
      congr 1
      funext a
      fin_cases a <;> simp
    rwa [e] at h

/-- **Witt cancellation** of a common first entry. -/
theorem diag_witt_cancel {n : ℕ} {g h : Fin (n + 1) → ℚ} (hg : ∀ i, g i ≠ 0) (h0 : g 0 = h 0)
    (hgh : IsCongr (diagonal g) (diagonal h)) :
    IsCongr (diagonal fun i : Fin n => g i.succ) (diagonal fun i : Fin n => h i.succ) := by
  have hh := (diag_congr_prod hg hgh).1
  obtain ⟨P, _, _, _, hP⟩ := hgh
  obtain ⟨c, hcd⟩ : ∃ c, c = g 0 := ⟨_, rfl⟩
  have hc : c ≠ 0 := hcd ▸ hg 0
  obtain ⟨G, hGd⟩ : ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ, G = diagonal g := ⟨_, rfl⟩
  rw [← hGd] at hP
  have hGs : Gᵀ = G := by rw [hGd, diagonal_transpose]
  have hsym : ∀ a b : Fin (n + 1) → ℚ, a ⬝ᵥ (G *ᵥ b) = b ⬝ᵥ (G *ᵥ a) := by
    intro a b
    rw [dotProduct_mulVec, ← mulVec_transpose, hGs, dotProduct_comm]
  have refl_isom : ∀ u : Fin (n + 1) → ℚ, u ⬝ᵥ (G *ᵥ u) ≠ 0 →
      ∃ T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ, T * G * Tᵀ = G ∧
        ∀ w, w ᵥ* T = w - (2 / (u ⬝ᵥ (G *ᵥ u)) * (w ⬝ᵥ (G *ᵥ u))) • u := by
    intro u hq
    obtain ⟨q, hqd⟩ : ∃ q, q = u ⬝ᵥ (G *ᵥ u) := ⟨_, rfl⟩
    rw [← hqd] at hq ⊢
    refine ⟨1 - (2 / q) • vecMulVec (G *ᵥ u) u, ?_, fun w => ?_⟩
    · have huG : u ᵥ* G = G *ᵥ u := by rw [← mulVec_transpose, hGs]
      have h1 : vecMulVec (G *ᵥ u) u * G = vecMulVec (G *ᵥ u) (G *ᵥ u) := by
        rw [vecMulVec_mul, huG]
      have h2 : G * vecMulVec u (G *ᵥ u) = vecMulVec (G *ᵥ u) (G *ᵥ u) := by
        rw [mul_vecMulVec]
      have h3 : vecMulVec (G *ᵥ u) (G *ᵥ u) * vecMulVec u (G *ᵥ u) =
          q • vecMulVec (G *ᵥ u) (G *ᵥ u) := by
        rw [vecMulVec_mul_vecMulVec, dotProduct_comm, ← hqd, vecMulVec_smul]
      have ht : (1 - (2 / q) • vecMulVec (G *ᵥ u) u)ᵀ = 1 - (2 / q) • vecMulVec u (G *ᵥ u) := by
        rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
      rw [ht, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, h1, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_smul, Matrix.sub_mul, h2, Matrix.smul_mul, h3, smul_smul]
      have hk : 2 / q * q = 2 := div_mul_cancel₀ _ hq
      rw [hk, two_smul, smul_sub, smul_add]
      abel
    · rw [vecMul_sub, vecMul_one, vecMul_smul, vecMul_vecMulVec, smul_smul]
  obtain ⟨w, hwd⟩ : ∃ w, w = P 0 := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v : Fin (n + 1) → ℚ, v = Pi.single 0 1 := ⟨_, rfl⟩
  have hww : w ⬝ᵥ (G *ᵥ w) = c := by
    have := congrFun (congrFun hP 0) 0
    rw [diagonal_apply_eq, ← h0, ← hcd, Matrix.mul_assoc] at this
    rw [← this, hwd]
    rfl
  have hvv : v ⬝ᵥ (G *ᵥ v) = c := by
    rw [hvd, single_one_dotProduct, hGd, mulVec_diagonal, Pi.single_eq_same, mul_one, hcd]
  have key : ∃ (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (σ : ℚ), T * G * Tᵀ = G ∧ σ ≠ 0 ∧
      w ᵥ* T = σ • v := by
    obtain ⟨b, hbd⟩ : ∃ b, b = w ⬝ᵥ (G *ᵥ v) := ⟨_, rfl⟩
    have hvw : v ⬝ᵥ (G *ᵥ w) = b := by rw [hsym, hbd]
    have qm : (w - v) ⬝ᵥ (G *ᵥ (w - v)) = 2 * (c - b) := by
      rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hww, hvv, hvw, ← hbd]
      ring
    have qp : (w + v) ⬝ᵥ (G *ᵥ (w + v)) = 2 * (c + b) := by
      rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hww, hvv, hvw, ← hbd]
      ring
    by_cases hb : c - b = 0
    · have hcb : b = c := (sub_eq_zero.mp hb).symm
      have hcc : c + c ≠ 0 := by
        rw [← two_mul]; exact mul_ne_zero two_ne_zero hc
      have hq : (w + v) ⬝ᵥ (G *ᵥ (w + v)) ≠ 0 := by
        rw [qp, hcb]; exact mul_ne_zero two_ne_zero hcc
      obtain ⟨T, hT, hw⟩ := refl_isom _ hq
      refine ⟨T, -1, hT, by norm_num, ?_⟩
      have hk : 2 / ((w + v) ⬝ᵥ (G *ᵥ (w + v))) * (w ⬝ᵥ (G *ᵥ (w + v))) = 1 := by
        rw [div_mul_eq_mul_div, div_eq_one_iff_eq hq, qp, mulVec_add, dotProduct_add, hww, ← hbd]
      rw [hw, hk, one_smul, neg_one_smul]
      abel
    · have hq : (w - v) ⬝ᵥ (G *ᵥ (w - v)) ≠ 0 := by
        rw [qm]; exact mul_ne_zero two_ne_zero hb
      obtain ⟨T, hT, hw⟩ := refl_isom _ hq
      refine ⟨T, 1, hT, one_ne_zero, ?_⟩
      have hk : 2 / ((w - v) ⬝ᵥ (G *ᵥ (w - v))) * (w ⬝ᵥ (G *ᵥ (w - v))) = 1 := by
        rw [div_mul_eq_mul_div, div_eq_one_iff_eq hq, qm, mulVec_sub, dotProduct_sub, hww, ← hbd]
      rw [hw, hk, one_smul, one_smul]
      abel
  obtain ⟨T, σ, hT, hσ, hwT⟩ := key
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = P * T := ⟨_, rfl⟩
  have hQ : Q * G * Qᵀ = diagonal h := by
    rw [← hP]
    conv_rhs => rw [← hT]
    rw [hQd]
    simp only [transpose_mul, Matrix.mul_assoc]
  have hQ0 : ∀ k, Q 0 k = σ * v k := by
    intro k
    have : Q 0 = w ᵥ* T := by rw [hQd, hwd]; rfl
    rw [this, hwT]; rfl
  have hentry : ∀ a b, ∑ k, Q a k * g k * Q b k = diagonal h a b := by
    intro a b
    rw [← hQ, Matrix.mul_apply, hGd]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_diagonal, transpose_apply]
  have hcol : ∀ i : Fin n, Q i.succ 0 = 0 := by
    intro i
    have := hentry i.succ 0
    rw [diagonal_apply_ne _ (Fin.succ_ne_zero i), Fintype.sum_eq_single 0 (fun k hk => by
      rw [hQ0, hvd, Pi.single_eq_of_ne hk, mul_zero, mul_zero]), hQ0, hvd, Pi.single_eq_same,
      mul_one] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact (mul_eq_zero.mp h1).resolve_right (hg 0)
    · exact absurd h1 hσ
  have htail : Q.submatrix Fin.succ Fin.succ * diagonal (fun i : Fin n => g i.succ) *
      (Q.submatrix Fin.succ Fin.succ)ᵀ = diagonal fun i : Fin n => h i.succ := by
    ext i j
    have := hentry i.succ j.succ
    rw [Fin.sum_univ_succ, hcol i, zero_mul, zero_mul, zero_add] at this
    have e : diagonal h i.succ j.succ = diagonal (fun i : Fin n => h i.succ) i j := by
      simp only [diagonal_apply, Fin.succ_inj]
    rw [← e, ← this, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_diagonal, transpose_apply, submatrix_apply, submatrix_apply]
  refine isCongr_of_det (Equiv.refl _) _ _ _ htail ?_
  rw [det_diagonal, Finset.prod_ne_zero_iff]
  exact fun i _ => hh _

lemma Step.cons {n : ℕ} (a : ℚ) {d f : Fin n → ℚ} (h : Step d f) :
    Step (Fin.cons a d : Fin (n + 1) → ℚ) (Fin.cons a f : Fin (n + 1) → ℚ) := by
  cases h with
  | sq c hc =>
    have e : (Fin.cons a (fun i => c i ^ 2 * d i) : Fin (n + 1) → ℚ) =
        fun i => (Fin.cons 1 c : Fin (n + 1) → ℚ) i ^ 2 * (Fin.cons a d : Fin (n + 1) → ℚ) i := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp
    rw [e]
    refine Step.sq _ _ fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa using hc i
  | two _ i k hik hrest h =>
    refine Step.two _ _ i.succ k.succ (fun e => hik (Fin.succ_injective _ e)) (fun j h1 h2 => ?_)
      (by simpa only [Fin.cons_succ] using h)
    revert h1 h2
    refine Fin.cases ?_ (fun j => ?_) j
    · intro _ _; simp
    · intro h1 h2
      simp only [Fin.cons_succ]
      exact hrest j (fun e => h1 (e ▸ rfl)) (fun e => h2 (e ▸ rfl))

lemma ChainEquiv.cons {n : ℕ} (a : ℚ) {d f : Fin n → ℚ} (h : ChainEquiv d f) :
    ChainEquiv (Fin.cons a d : Fin (n + 1) → ℚ) (Fin.cons a f : Fin (n + 1) → ℚ) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ s ih => exact Relation.ReflTransGen.tail ih (s.cons a)

private lemma chain_of_congr : ∀ {n : ℕ} (d e : Fin n → ℚ), (∀ i, d i ≠ 0) →
    IsCongr (diagonal d) (diagonal e) → ChainEquiv d e := by
  intro n
  induction n with
  | zero =>
    intro d e _ _
    rw [Subsingleton.elim d e]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro d e hd h
    have he := (diag_congr_prod hd h).1
    obtain ⟨P, _, _, _, hP⟩ := id h
    have hsum : ∑ j, d j * P 0 j ^ 2 = e 0 := by
      have := congrFun (congrFun hP 0) 0
      rw [diagonal_apply_eq, Matrix.mul_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_diagonal, transpose_apply]; ring
    obtain ⟨f, hdf, i, hfi⟩ := chain_represents (he 0) _ d (P 0) rfl hd hsum
    obtain ⟨g, hgd⟩ : ∃ g, g = f ∘ Equiv.swap 0 i := ⟨_, rfl⟩
    have hfg : ChainEquiv f g := hgd ▸ chain_swap f 0 i
    have hdg : ChainEquiv d g := Relation.ReflTransGen.trans hdf hfg
    have hg := (diag_congr_prod hd hdg.isCongr).1
    have hg0 : g 0 = e 0 := by rw [hgd]; simp [hfi]
    have hge : IsCongr (diagonal g) (diagonal e) := hdg.isCongr.symm.trans h
    have htail := diag_witt_cancel hg hg0 hge
    have hc := ChainEquiv.cons (g 0) (ih _ _ (fun i => hg i.succ) htail)
    have e1 : (Fin.cons (g 0) (fun i : Fin n => g i.succ) : Fin (n + 1) → ℚ) = g :=
      Fin.cons_self_tail g
    have e2 : (Fin.cons (g 0) (fun i : Fin n => e i.succ) : Fin (n + 1) → ℚ) = e := by
      rw [hg0]; exact Fin.cons_self_tail e
    rw [e1, e2] at hc
    exact Relation.ReflTransGen.trans hdg hc

/-- **Witt's chain-equivalence theorem** for nondegenerate diagonal forms over `ℚ`. -/
theorem chainEquiv_iff_isCongr {n : ℕ} {d e : Fin n → ℚ} (hd : ∀ i, d i ≠ 0) :
    ChainEquiv d e ↔ IsCongr (diagonal d) (diagonal e) :=
  ⟨ChainEquiv.isCongr, chain_of_congr d e hd⟩

/-- **Hasse-Witt invariance.** -/
theorem hasse_congr_eq {n : ℕ} {d e : Fin n → ℚ} (hd : ∀ i, d i ≠ 0)
    (h : IsCongr (diagonal d) (diagonal e)) : hasse p hp d = hasse p hp e :=
  ((chainEquiv_iff_isCongr hd).mpr h).hasse_eq hp hd

theorem hasse_comp_perm {n : ℕ} (d : Fin n → ℚ) (hd : ∀ i, d i ≠ 0) (σ : Equiv.Perm (Fin n)) :
    hasse p hp (d ∘ σ) = hasse p hp d := by
  refine (hasse_congr_eq hp hd ?_).symm
  rw [← submatrix_diagonal_equiv]
  exact isCongr_reindex _ σ

/-- Every diagonalisation of a symmetric matrix with nonzero leading minors has the telescoped
    Hasse invariant. -/
theorem hasse_of_isCongr_leadingMinors {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (hB : Bᵀ = B)
    (hD : ∀ k ≤ n, leadingMinor B k ≠ 0) {e : Fin n → ℚ} (h : IsCongr B (diagonal e)) :
    hasse p hp e = ∏ k ∈ Finset.Ico 1 n,
      hilbertSym p hp (leadingMinor B k) (-leadingMinor B (k + 1)) := by
  obtain ⟨d, hd, hc, hh⟩ := exists_diag_hasse_leadingMinors B hB hD
  rw [← hh p hp]
  exact (hasse_congr_eq hp hd (hc.symm.trans h)).symm

end HilbertWitt
end ConwayLattice

#print axioms ConwayLattice.HilbertWitt.hilbertSym_one_sub
#print axioms ConwayLattice.HilbertWitt.hilbertSym_eq_of_represents
#print axioms ConwayLattice.HilbertWitt.diag_congr_prod
#print axioms ConwayLattice.HilbertWitt.hilbertSym_congr_two
#print axioms ConwayLattice.HilbertWitt.hasse_removeNth
#print axioms ConwayLattice.HilbertWitt.isCongr_fromBlocks
#print axioms ConwayLattice.HilbertWitt.Step.isCongr
#print axioms ConwayLattice.HilbertWitt.Step.ne_zero
#print axioms ConwayLattice.HilbertWitt.ChainEquiv.isCongr
#print axioms ConwayLattice.HilbertWitt.Step.hasse_eq
#print axioms ConwayLattice.HilbertWitt.ChainEquiv.hasse_eq
#print axioms ConwayLattice.HilbertWitt.diag_witt_cancel
#print axioms ConwayLattice.HilbertWitt.Step.cons
#print axioms ConwayLattice.HilbertWitt.ChainEquiv.cons
#print axioms ConwayLattice.HilbertWitt.chainEquiv_iff_isCongr
#print axioms ConwayLattice.HilbertWitt.hasse_congr_eq
#print axioms ConwayLattice.HilbertWitt.hasse_comp_perm
#print axioms ConwayLattice.HilbertWitt.hasse_of_isCongr_leadingMinors
