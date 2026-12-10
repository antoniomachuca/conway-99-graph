/-
  Corank-2 (rank-13) W15 Hasse–Witt obstruction for `M_sS` of a `QuotientSystem Q S`.

  Closes the Lean formalization gap noted in `docs/hz2_paths/84_wave6_hilbert_witt_and_v5.md` §3.3:
  1. Local-square predicate `IsPadicSquareInt` / `IsPadicSquare` and exact equivalence with
     triviality of the explicit-formula Hilbert symbol `hilbertSym p hp`.
  2. Algebraic corank-2 Hasse invariant formula for `B ⊥ ⟨a, b⟩` with `ab ≡ det B` mod squares.
  3. Extension of any nonsingular `m`-pivot (`m < 15`) of `M_sS` to a nonsingular `(m + 1)`-pivot,
     in particular rank 13 → 14.
  4. Rank-13 W15 obstruction: for every `QuotientSystem Q S`, every nonsingular 13-pivot `P` of
     `M_sS`, and every prime `p` such that `-det(M_sS|_{P,P})` is a `p`-adic square,
     `(∏_{1 ≤ k < 13} (D_k, -D_{k+1})_p) · (D₁₃, -1)_p = c_p(W15)`.

  These are necessary conditions on a `QuotientSystem`; none of them refutes one.
  `r00` and `hZ2` remain PENDING.
-/
import ConwayLattice.HilbertReciprocityW15

namespace ConwayLattice
namespace HilbertWitt

open Matrix ConwayLattice ConwayLattice.MsSHasseW15 ConwayLattice.Corank0SqBridge
  ConwayLattice.MsSExactSquare
open Matrix99.Z2Quotient (QuotientSystem)
open ConwayLattice.R13Bridge (Rank22System mkRank22System)

/-! ## 1. Local squares and the explicit-formula Hilbert symbol -/

/-- Local square predicate on nonzero integers at a prime `p`:
    even `p`-adic valuation, and unit part `≡ 1 (mod 8)` for `p = 2` or a quadratic residue mod `p`
    for odd `p`. -/
def IsPadicSquareInt (p : ℕ) (hp : p.Prime) (m : ℤ) : Prop :=
  have : Fact p.Prime := ⟨hp⟩
  m ≠ 0 ∧ Even (padicValInt p m) ∧
    if p = 2 then unitPart p m % 8 = 1 else legendreSym p (unitPart p m) = 1

/-- Local square predicate on rationals at a prime `p`, via the integer square-class
    representative `intRep a = a.num * a.den`. -/
def IsPadicSquare (p : ℕ) (hp : p.Prime) (a : ℚ) : Prop :=
  IsPadicSquareInt p hp (intRep a)

lemma padicValInt_neg_eq {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : m ≠ 0) :
    padicValInt p (-m) = padicValInt p m := by
  obtain ⟨α, u, hu, rfl⟩ := exists_pow_mul hp hm
  have hnu : ¬ (p : ℤ) ∣ -u := fun h => hu (dvd_neg.mp h)
  have e : -((p : ℤ) ^ α * u) = (p : ℤ) ^ α * (-u) := by ring
  rw [e, padicValInt_pow_mul hp α hnu, padicValInt_pow_mul hp α hu]

lemma unitPart_neg_eq {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : m ≠ 0) :
    unitPart p (-m) = -unitPart p m := by
  obtain ⟨α, u, hu, rfl⟩ := exists_pow_mul hp hm
  have hnu : ¬ (p : ℤ) ∣ -u := fun h => hu (dvd_neg.mp h)
  have e : -((p : ℤ) ^ α * u) = (p : ℤ) ^ α * (-u) := by ring
  rw [e, unitPart_pow_mul hp α hnu, unitPart_pow_mul hp α hu]

theorem isPadicSquareInt_iff_exists {p : ℕ} (hp : p.Prime) {m : ℤ} :
    IsPadicSquareInt p hp m ↔
      ∃ (α : ℕ) (u : ℤ), ¬ (p : ℤ) ∣ u ∧ m = (p : ℤ) ^ α * u ∧ Even α ∧
        (if p = 2 then u % 8 = 1
         else have : Fact p.Prime := ⟨hp⟩; legendreSym p u = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨hm0, hev, hunit⟩
    obtain ⟨α, u, hu, rfl⟩ := exists_pow_mul hp hm0
    rw [padicValInt_pow_mul hp α hu] at hev
    rw [unitPart_pow_mul hp α hu] at hunit
    exact ⟨α, u, hu, rfl, hev, hunit⟩
  · rintro ⟨α, u, hu, rfl, hev, hunit⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hu0 : u ≠ 0 := fun e => hu (e ▸ dvd_zero _)
    refine ⟨mul_ne_zero (pow_ne_zero α hp0) hu0, ?_, ?_⟩
    · rwa [padicValInt_pow_mul hp α hu]
    · rwa [unitPart_pow_mul hp α hu]

theorem isPadicSquareInt_neg_iff {p : ℕ} (hp : p.Prime) (m : ℤ) :
    IsPadicSquareInt p hp (-m) ↔
      m ≠ 0 ∧ Even (padicValInt p m) ∧
        (if p = 2 then unitPart p m % 8 = 7
         else have : Fact p.Prime := ⟨hp⟩; legendreSym p (-unitPart p m) = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold IsPadicSquareInt
  constructor
  · rintro ⟨hm0, hev, hunit⟩
    have hm : m ≠ 0 := neg_ne_zero.mp hm0
    rw [padicValInt_neg_eq hp hm] at hev
    rw [unitPart_neg_eq hp hm] at hunit
    refine ⟨hm, hev, ?_⟩
    split_ifs at hunit ⊢ with h2
    · omega
    · exact hunit
  · rintro ⟨hm, hev, hunit⟩
    refine ⟨neg_ne_zero.mpr hm, ?_, ?_⟩
    · rwa [padicValInt_neg_eq hp hm]
    · rw [unitPart_neg_eq hp hm]
      split_ifs at hunit ⊢ with h2
      · omega
      · exact hunit

theorem isPadicSquare_intCast {p : ℕ} (hp : p.Prime) (m : ℤ) :
    IsPadicSquare p hp (m : ℚ) ↔ IsPadicSquareInt p hp m := by
  unfold IsPadicSquare
  have e : intRep (m : ℚ) = m := by simp [intRep]
  rw [e]

theorem isPadicSquareInt_mul_sq {p : ℕ} (hp : p.Prime) {m k : ℤ} (hk : k ≠ 0) :
    IsPadicSquareInt p hp (m * k ^ 2) ↔ IsPadicSquareInt p hp m := by
  have : Fact p.Prime := ⟨hp⟩
  have not_dvd_mul' : ∀ {x y : ℤ}, ¬ (p : ℤ) ∣ x → ¬ (p : ℤ) ∣ y → ¬ (p : ℤ) ∣ x * y :=
    fun hx hy h => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim hx hy
  obtain ⟨γ, w, hw, rfl⟩ := exists_pow_mul hp hk
  have hw2 : ¬ (p : ℤ) ∣ w ^ 2 := by rw [sq]; exact not_dvd_mul' hw hw
  have hsq : ((p : ℤ) ^ γ * w) ^ 2 = (p : ℤ) ^ (2 * γ) * w ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm γ 2]
  have hmod8 : p = 2 → ∀ u : ℤ, (u * w ^ 2) % 8 = u % 8 := by
    intro h2 u
    subst h2
    obtain ⟨q, hq⟩ := odd_of_not_two_dvd hw
    have hw8 : w ^ 2 % 8 = 1 := by
      rcases Int.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have : w ^ 2 = 8 * (2 * r ^ 2 + r) + 1 := by rw [hq]; ring
        rw [this]; omega
      · have : w ^ 2 = 8 * (2 * r ^ 2 + 3 * r + 1) + 1 := by rw [hq]; ring
        rw [this]; omega
    rw [Int.mul_emod, hw8, mul_one, Int.emod_emod]
  have hleg : p ≠ 2 → ∀ u : ℤ, legendreSym p (u * w ^ 2) = legendreSym p u := by
    intro _ u
    have hw0 : (w : ZMod p) ≠ 0 := fun e => hw ((ZMod.intCast_zmod_eq_zero_iff_dvd w p).mp e)
    rw [legendreSym.mul, legendreSym.sq_one' p hw0, mul_one]
  by_cases hm0 : m = 0
  · subst hm0
    simp [IsPadicSquareInt]
  · obtain ⟨α, u, hu, rfl⟩ := exists_pow_mul hp hm0
    have e : (p : ℤ) ^ α * u * ((p : ℤ) ^ γ * w) ^ 2 = (p : ℤ) ^ (α + 2 * γ) * (u * w ^ 2) := by
      rw [hsq, pow_add]; ring
    have huw : ¬ (p : ℤ) ∣ u * w ^ 2 := not_dvd_mul' hu hw2
    rw [isPadicSquareInt_iff_exists, isPadicSquareInt_iff_exists]
    constructor
    · rintro ⟨α', u', hu', heq, hev, hunit⟩
      have hα : α' = α + 2 * γ := by
        have := congrArg (padicValInt p) heq
        rw [e, padicValInt_pow_mul hp _ huw, padicValInt_pow_mul hp _ hu'] at this
        exact this.symm
      have hu'' : u' = u * w ^ 2 := by
        have := congrArg (unitPart p) heq
        rw [e, unitPart_pow_mul hp _ huw, unitPart_pow_mul hp _ hu'] at this
        exact this.symm
      refine ⟨α, u, hu, rfl, ?_, ?_⟩
      · rw [hα] at hev
        rcases hev with ⟨r, hr⟩
        exact ⟨r - γ, by omega⟩
      · rw [hu''] at hunit
        split_ifs at hunit ⊢ with h2
        · rwa [hmod8 h2 u] at hunit
        · dsimp only at hunit ⊢; rwa [hleg h2 u] at hunit
    · rintro ⟨α', u', hu', heq, hev, hunit⟩
      have hα : α' = α := by
        have := congrArg (padicValInt p) heq
        rw [padicValInt_pow_mul hp _ hu, padicValInt_pow_mul hp _ hu'] at this
        exact this.symm
      have hu'' : u' = u := by
        have := congrArg (unitPart p) heq
        rw [unitPart_pow_mul hp _ hu, unitPart_pow_mul hp _ hu'] at this
        exact this.symm
      rw [hα] at hev
      rw [hu''] at hunit
      refine ⟨α + 2 * γ, u * w ^ 2, huw, e, hev.add (even_two_mul γ), ?_⟩
      split_ifs at hunit ⊢ with h2
      · rwa [hmod8 h2 u]
      · dsimp only at hunit ⊢; rwa [hleg h2 u]

theorem isPadicSquare_mul_sq {p : ℕ} (hp : p.Prime) {a s : ℚ} (hs : s ≠ 0) :
    IsPadicSquare p hp (a * s ^ 2) ↔ IsPadicSquare p hp a := by
  by_cases ha : a = 0
  · subst ha; simp [IsPadicSquare, IsPadicSquareInt, intRep]
  · unfold IsPadicSquare
    have hd1 : ((a * s ^ 2).den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (a * s ^ 2).den_nz
    have hd2 : (a.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hsnum : s.num ≠ 0 := Rat.num_ne_zero.mpr hs
    have hsden : (s.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
    have key : intRep (a * s ^ 2) * ((a.den : ℤ) * (s.den : ℤ)) ^ 2 =
        intRep a * (((a * s ^ 2).den : ℤ) * s.num) ^ 2 := by
      have hq : (intRep (a * s ^ 2) : ℚ) * ((a.den : ℚ) * (s.den : ℚ)) ^ 2 =
          (intRep a : ℚ) * (((a * s ^ 2).den : ℚ) * (s.num : ℚ)) ^ 2 := by
        rw [intRep_cast, intRep_cast, ← Rat.mul_den_eq_num s]
        ring
      exact_mod_cast hq
    rw [← isPadicSquareInt_mul_sq hp (mul_ne_zero hd2 hsden), key,
      isPadicSquareInt_mul_sq hp (mul_ne_zero hd1 hsnum)]

/-- A `p`-adic square integer pairs trivially with every nonzero integer under `hilInt`. -/
theorem hilInt_eq_one_of_isPadicSquareInt {p : ℕ} (hp : p.Prime) {m n : ℤ}
    (hm : IsPadicSquareInt p hp m) (hn : n ≠ 0) : hilInt p hp m n = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨α, u, hu, rfl, hev, hunit⟩ := (isPadicSquareInt_iff_exists hp).mp hm
  obtain ⟨β, v, hv, rfl⟩ := exists_pow_mul hp hn
  rw [hilInt_decomp hp α β hu hv]
  by_cases h2 : p = 2
  · subst h2
    rw [if_pos rfl] at hunit
    have ou := odd_of_not_two_dvd hu
    have ov := odd_of_not_two_dvd hv
    have hh : hil2 u v = 1 := if_neg fun h => by omega
    have hu8 : (u : ZMod 8) = 1 := by
      rw [← ZMod.intCast_mod u 8, show u % ((8 : ℕ) : ℤ) = 1 from hunit]
      rfl
    have hχu : ZMod.χ₈ (u : ZMod 8) = 1 := by rw [hu8]; decide
    have hχv : ZMod.χ₈ (v : ZMod 8) ^ α = 1 := by
      rw [← neg_one_pow_omgS ov, ← pow_mul]
      exact (hev.mul_left _).neg_one_pow
    rw [serreSym_two ou ov, hh, hχv, hχu, one_pow, one_mul, mul_one]
  · rw [if_neg h2] at hunit
    have hsign : (-1 : ℤ) ^ (α * β * ((p - 1) / 2)) = 1 :=
      ((hev.mul_right _).mul_right _).neg_one_pow
    have hlv : legendreSym p v ^ α = 1 := by
      rcases legendre_unit hv with e | e
      · rw [e, one_pow]
      · rw [e]; exact hev.neg_one_pow
    rw [serreSym_odd h2, hsign, hunit, one_pow, hlv, one_mul, mul_one]

/-- A `p`-adic square rational pairs trivially on the left under `hilbertSym`. -/
theorem hilbertSym_eq_one_of_isPadicSquare {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : IsPadicSquare p hp a) (hb : b ≠ 0) : hilbertSym p hp a b = 1 :=
  hilInt_eq_one_of_isPadicSquareInt hp ha (intRep_ne_zero hb)

/-- A `p`-adic square rational pairs trivially on the right under `hilbertSym`. -/
theorem hilbertSym_eq_one_of_isPadicSquare_right {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : a ≠ 0) (hb : IsPadicSquare p hp b) : hilbertSym p hp a b = 1 := by
  rw [hilbertSym_symm]
  exact hilbertSym_eq_one_of_isPadicSquare hp hb ha

private lemma exists_odd_prime_nonresidue {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ v : ℤ, ¬ (p : ℤ) ∣ v ∧ have : Fact p.Prime := ⟨hp⟩; legendreSym p v = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1ne : (1 : ZMod p) ≠ -1 := by
    intro h
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by
      rw [show ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 by norm_num]
      calc (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by nth_rw 1 [h]
        _ = 0 := neg_add_cancel 1
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  have hsub : S ⊆ (Finset.univ.erase (-1 : ZMod p)).image (fun x : ZMod p => x ^ 2) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    by_cases hx : x = -1
    · subst hx
      exact Finset.mem_image.mpr ⟨1, Finset.mem_erase.mpr ⟨h1ne, Finset.mem_univ _⟩, by ring⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
  have hcard : S.card < (Finset.univ : Finset (ZMod p)).card := by
    calc S.card ≤ ((Finset.univ.erase (-1 : ZMod p)).image (fun x : ZMod p => x ^ 2)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.erase (-1 : ZMod p)).card := Finset.card_image_le
      _ < (Finset.univ : Finset (ZMod p)).card :=
          Finset.card_erase_lt_of_mem (Finset.mem_univ _)
  obtain ⟨y, _, hyS⟩ : ∃ y ∈ (Finset.univ : Finset (ZMod p)), y ∉ S :=
    Finset.exists_mem_notMem_of_card_lt_card hcard
  have hnsq : ¬ IsSquare y := by
    rintro ⟨x, rfl⟩
    exact hyS (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, by ring⟩)
  obtain ⟨v, hv⟩ := ZMod.intCast_surjective y
  have hdv : ¬ (p : ℤ) ∣ v := by
    intro hd
    have hy0 : y = 0 := by rw [← hv]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mpr hd
    exact hnsq ⟨0, by rw [hy0]; ring⟩
  refine ⟨v, hdv, ?_⟩
  rcases legendre_unit hdv with h | h
  · exfalso
    have hsq := (legendreSym.eq_one_iff p (by rw [hv]; exact fun h0 => hnsq ⟨0, by rw [h0]; ring⟩)).mp h
    rw [hv] at hsq
    exact hnsq hsq
  · exact h

/-- Exactness of `IsPadicSquare`: a nonzero rational `a` is a `p`-adic square iff `(a, b)_p = 1`
    for every nonzero rational `b`. -/
theorem isPadicSquare_iff_forall_hilbertSym_eq_one {p : ℕ} (hp : p.Prime) {a : ℚ} (ha : a ≠ 0) :
    IsPadicSquare p hp a ↔ ∀ b : ℚ, b ≠ 0 → hilbertSym p hp a b = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · exact fun h _ hb => hilbertSym_eq_one_of_isPadicSquare hp h hb
  · intro hall
    have hm0 := intRep_ne_zero ha
    obtain ⟨α, u, hu, he⟩ := exists_pow_mul hp hm0
    have hint : ∀ n : ℤ, n ≠ 0 → hilInt p hp (intRep a) n = 1 := by
      intro n hn
      have h1 := hall (n : ℚ) (by exact_mod_cast hn)
      have h2 : hilbertSym p hp a (n : ℚ) = hilInt p hp (intRep a) n :=
        hilbertSym_eq_hilInt hp (eq_intRep_mul_sq a) (s := (a.den : ℚ)⁻¹) (t := 1) (by ring)
          hm0 hn (inv_ne_zero (by exact_mod_cast a.den_nz)) one_ne_zero
      exact h2.symm.trans h1
    rw [IsPadicSquare, isPadicSquareInt_iff_exists]
    refine ⟨α, u, hu, he, ?_⟩
    by_cases h2 : p = 2
    · subst h2
      have ou := odd_of_not_two_dvd hu
      have h5 : serreSym 2 α u 0 5 = 1 := by
        have := hint 5 (by decide)
        rw [he, show (5 : ℤ) = ((2 : ℕ) : ℤ) ^ 0 * 5 by norm_num,
          hilInt_decomp Nat.prime_two α 0 hu (by decide)] at this
        exact this
      have h3 : serreSym 2 α u 0 3 = 1 := by
        have := hint 3 (by decide)
        rw [he, show (3 : ℤ) = ((2 : ℕ) : ℤ) ^ 0 * 3 by norm_num,
          hilInt_decomp Nat.prime_two α 0 hu (by decide)] at this
        exact this
      have h2t : serreSym 2 α u 1 1 = 1 := by
        have := hint 2 (by decide)
        rw [he, show (2 : ℤ) = ((2 : ℕ) : ℤ) ^ 1 * 1 by norm_num,
          hilInt_decomp Nat.prime_two α 1 hu (by decide)] at this
        exact this
      have hil5 : hil2 u 5 = 1 := if_neg fun h => absurd h.2 (by decide)
      have hil1 : hil2 u 1 = 1 := if_neg fun h => absurd h.2 (by decide)
      rw [serreSym_two ou (by decide : Odd (5 : ℤ)), hil5,
        show ZMod.χ₈ ((5 : ℤ) : ZMod 8) = -1 by decide, pow_zero, one_mul, mul_one] at h5
      have hev : Even α := by
        rcases Nat.even_or_odd α with h | h
        · exact h
        · rw [h.neg_one_pow] at h5; exact absurd h5 (by decide)
      rw [serreSym_two ou (by decide : Odd (3 : ℤ)), show ZMod.χ₈ ((3 : ℤ) : ZMod 8) = -1 by decide,
        hev.neg_one_pow, pow_zero, mul_one, mul_one] at h3
      rw [serreSym_two ou (by decide : Odd (1 : ℤ)), hil1,
        show ZMod.χ₈ ((1 : ℤ) : ZMod 8) = 1 by decide, one_pow, pow_one, one_mul, one_mul] at h2t
      refine ⟨hev, ?_⟩
      rw [if_pos rfl]
      have hmod4 : u % 4 ≠ 3 := by
        intro hc
        have : hil2 u 3 = -1 := by unfold hil2; rw [if_pos ⟨hc, by decide⟩]
        rw [this] at h3; exact absurd h3 (by decide)
      have h8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by
        obtain ⟨k, hk⟩ := ou; omega
      have hχ : ZMod.χ₈ (((u % 8 : ℤ)) : ZMod 8) = 1 := by
        have hcast : ((u % 8 : ℤ) : ZMod 8) = (u : ZMod 8) := ZMod.intCast_mod u 8
        rwa [hcast]
      rcases h8 with r | r | r | r
      · exact r
      · omega
      · rw [r] at hχ; exact absurd hχ (by decide)
      · omega
    · obtain ⟨v, hv, hlv⟩ := exists_odd_prime_nonresidue hp h2
      have hv0 : v ≠ 0 := fun e => hv (e ▸ dvd_zero _)
      have htv : serreSym p α u 0 v = 1 := by
        have := hint ((p : ℤ) ^ 0 * v) (by rw [pow_zero, one_mul]; exact hv0)
        rw [he, hilInt_decomp hp α 0 hu hv] at this
        exact this
      rw [serreSym_odd h2, Nat.mul_zero, Nat.zero_mul, pow_zero, pow_zero, one_mul, one_mul,
        hlv] at htv
      have hev : Even α := by
        rcases Nat.even_or_odd α with h | h
        · exact h
        · rw [h.neg_one_pow] at htv; exact absurd htv (by decide)
      have hp1 : ¬ (p : ℤ) ∣ 1 := (Nat.prime_iff_prime_int.mp hp).not_dvd_one
      have htp : serreSym p α u 1 1 = 1 := by
        have := hint ((p : ℤ) ^ 1 * 1) (by rw [pow_one, mul_one]; exact_mod_cast hp.ne_zero)
        rw [he, hilInt_decomp hp α 1 hu hp1] at this
        exact this
      rw [serreSym_odd h2, ((hev.mul_right _).mul_right _).neg_one_pow, one_mul, pow_one,
        legendreSym.at_one, one_pow, mul_one] at htp
      refine ⟨hev, ?_⟩
      rw [if_neg h2]
      exact htp

/-! ## 2. Algebraic corank-2 Hasse invariant formula -/

/-- **Corank-2 Hasse formula:** appending `⟨a, b⟩` with `ab ≡ D ≡ ∏ d_i` (mod squares) multiplies
    the Hasse invariant by `(D, -1)_p · (a, -D)_p`. -/
theorem hasse_corank_two {p : ℕ} (hp : p.Prime) {n : ℕ} (d : Fin n → ℚ) (hd : ∀ i, d i ≠ 0)
    {D a b s t : ℚ} (hD : D ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hprod : ∏ i, d i = D * s ^ 2) (hab : a * b = D * t ^ 2) :
    hasse p hp (Fin.snoc (Fin.snoc d a : Fin (n + 1) → ℚ) b : Fin (n + 2) → ℚ) =
      hasse p hp d * hilbertSym p hp D (-1) * hilbertSym p hp a (-D) := by
  have hda : ∀ i : Fin (n + 1), (Fin.snoc d a : Fin (n + 1) → ℚ) i ≠ 0 := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]; exact hd j
  have hproda : (∏ i : Fin (n + 1), (Fin.snoc d a : Fin (n + 1) → ℚ) i) = (∏ i, d i) * a := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hDa : hilbertSym p hp (∏ i, d i) a = hilbertSym p hp D a := by
    rw [hprod, hilbertSym_mul_sq_left hp hD ha hs]
  have hDab : hilbertSym p hp ((∏ i, d i) * a) b = hilbertSym p hp D b * hilbertSym p hp a b := by
    rw [hilbertSym_mul_left hp (Finset.prod_ne_zero_iff.mpr fun i _ => hd i) ha hb, hprod,
      hilbertSym_mul_sq_left hp hD hb hs]
  have hD_ab : hilbertSym p hp D a * hilbertSym p hp D b = hilbertSym p hp D (-1) := by
    rw [← hilbertSym_mul_right hp ha hb hD, hab, hilbertSym_mul_sq_right hp hD hD ht,
      hilbertSym_self hp hD]
  have hab_eq : hilbertSym p hp a b = hilbertSym p hp a (-D) := by
    have hneg : b * a ^ 2 = (-a) * (-(a * b)) := by ring
    have hna : -a ≠ 0 := neg_ne_zero.mpr ha
    have hnab : -(a * b) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha hb)
    have hnegD : -(a * b) = (-D) * t ^ 2 := by rw [hab]; ring
    rw [← hilbertSym_mul_sq_right hp ha hb ha, hneg, hilbertSym_mul_right hp hna hnab ha,
      hilbertSym_neg_self hp ha, one_mul, hnegD,
      hilbertSym_mul_sq_right hp ha (neg_ne_zero.mpr hD) ht]
  rw [hasse_snoc hp _ b hda hb, hasse_snoc hp d a hd ha, hproda, hDa, hDab, hab_eq]
  calc hasse p hp d * hilbertSym p hp D a * (hilbertSym p hp D b * hilbertSym p hp a (-D))
      = hasse p hp d * (hilbertSym p hp D a * hilbertSym p hp D b) * hilbertSym p hp a (-D) := by
        ring
    _ = hasse p hp d * hilbertSym p hp D (-1) * hilbertSym p hp a (-D) := by rw [hD_ab]

/-- When `-D` is a `p`-adic square, `(a, -D)_p = 1` drops out of the corank-2 Hasse formula. -/
theorem hasse_corank_two_of_isPadicSquare {p : ℕ} (hp : p.Prime) {n : ℕ} (d : Fin n → ℚ)
    (hd : ∀ i, d i ≠ 0) {D a b s t : ℚ} (hD : D ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0)
    (ht : t ≠ 0) (hprod : ∏ i, d i = D * s ^ 2) (hab : a * b = D * t ^ 2)
    (hsq : IsPadicSquare p hp (-D)) :
    hasse p hp (Fin.snoc (Fin.snoc d a : Fin (n + 1) → ℚ) b : Fin (n + 2) → ℚ) =
      hasse p hp d * hilbertSym p hp D (-1) := by
  rw [hasse_corank_two hp d hd hD ha hb hs ht hprod hab,
    hilbertSym_eq_one_of_isPadicSquare_right hp ha hsq, mul_one]

/-! ## 3. Positive definiteness and pivot extension `m → m + 1` for `M_sS` -/

private lemma isCongr_fromBlocks_het {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β']
    {A : Matrix α α ℚ} {A' : Matrix α' α' ℚ} {C : Matrix β β ℚ} {C' : Matrix β' β' ℚ}
    (h1 : IsCongr A A') (h2 : IsCongr C C') :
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

private lemma posQ_det_pos {n : ℕ} {F : Matrix (Fin n) (Fin n) ℚ} (hFs : Fᵀ = F) (hF : PosQ F) :
    0 < F.det := by
  have hm := hF.leadingMinor_ne_zero
  obtain ⟨d, _, hc, _⟩ := exists_diag_hasse_leadingMinors F hFs hm
  have hpos : ∀ i, 0 < d i := by
    intro i
    have := (hF.congr hc) (Pi.single i 1) (by simp)
    rwa [single_one_dotProduct, mulVec_diagonal, Pi.single_eq_same, mul_one] at this
  obtain ⟨P, R, hPR, _, hP⟩ := hc
  have hP0 : P.det ≠ 0 := by
    intro e
    have := congrArg Matrix.det hPR
    rw [det_mul, e, zero_mul, det_one] at this
    exact zero_ne_one this
  have hdet : P.det ^ 2 * F.det = ∏ i, d i := by
    have := congrArg Matrix.det hP
    rw [det_mul, det_mul, det_transpose, det_diagonal] at this
    rw [← this]; ring
  have hprod : 0 < ∏ i, d i := Finset.prod_pos fun i _ => hpos i
  rw [← hdet] at hprod
  exact pos_of_mul_pos_right hprod (sq_nonneg P.det)

private lemma isCongr_schur_last {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (hB : Bᵀ = B)
    (hA : (B.submatrix Fin.castSucc Fin.castSucc).det ≠ 0) (hBdet : B.det ≠ 0) :
    IsCongr B (fromBlocks (B.submatrix Fin.castSucc Fin.castSucc) 0 0
      (diagonal fun _ : Fin 1 => B.det / (B.submatrix Fin.castSucc Fin.castSucc).det)) := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let Bb := B.submatrix e e
  have hBbs : Bbᵀ = Bb := by simp only [Bb, transpose_submatrix, hB]
  obtain ⟨A, hAdef⟩ : ∃ A, A = Bb.toBlocks₁₁ := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = Bb.toBlocks₁₂ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Bb.toBlocks₂₂ := ⟨_, rfl⟩
  have hAeq : A = B.submatrix Fin.castSucc Fin.castSucc := by
    rw [hAdef]; rfl
  have hAdet : A.det ≠ 0 := hAeq ▸ hA
  have hAs : Aᵀ = A := by
    ext i j
    rw [hAdef]
    exact congrFun (congrFun hBbs (Sum.inl i)) (Sum.inl j)
  have h21 : Bb.toBlocks₂₁ = cᵀ := by
    ext i j
    rw [hcdef]
    exact (congrFun (congrFun hBbs (Sum.inr i)) (Sum.inl j)).symm
  have hBb : Bb = fromBlocks A c cᵀ δ := by
    rw [← h21, hAdef, hcdef, hδ, fromBlocks_toBlocks]
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet
  have hAinv : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAs]
  let L : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℚ := fromBlocks 1 0 (-(cᵀ * A⁻¹)) 1
  let s : Matrix (Fin 1) (Fin 1) ℚ := δ - cᵀ * A⁻¹ * c
  have hL : L * Bb * Lᵀ = fromBlocks A 0 0 s := by
    have h1 : L * Bb = fromBlocks A c 0 s := by
      rw [hBb]
      simp only [L, s, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
        Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul A hAu, Matrix.mul_one,
        sub_eq_add_neg, add_comm, add_neg_cancel]
    rw [h1]
    simp only [L, fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
      transpose_neg, transpose_mul, transpose_transpose, hAinv, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv A hAu,
      Matrix.one_mul, neg_add_cancel, neg_zero, zero_add]
  have hLdet : L.det = 1 := by simp [L]
  have hBbdet : Bb.det = B.det := det_submatrix_equiv_self e B
  have hs : s 0 0 = B.det / A.det := by
    have h1 := congrArg Matrix.det hL
    rw [det_mul, det_mul, det_transpose, hLdet, one_mul, mul_one, det_fromBlocks_zero₁₂,
      det_fin_one s, hBbdet] at h1
    rw [h1, mul_div_cancel_left₀ _ hAdet]
  have hL' : L * Bb * Lᵀ = fromBlocks A 0 0 (diagonal fun _ : Fin 1 => B.det / A.det) := by
    rw [hL]
    congr 1
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, diagonal_apply_eq, hs]
  have hGdet : (fromBlocks A 0 0 (diagonal fun _ : Fin 1 => B.det / A.det)).det ≠ 0 := by
    rw [det_fromBlocks_zero₁₂, det_diagonal, Fin.prod_univ_one]
    exact mul_ne_zero hAdet (div_ne_zero hBdet hAdet)
  have h2 : IsCongr Bb (fromBlocks A 0 0 (diagonal fun _ : Fin 1 => B.det / A.det)) :=
    isCongr_of_det (Equiv.refl _) _ _ L hL' hGdet
  rw [hAeq] at h2
  exact (isCongr_reindex B e).trans h2

variable {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}

/-- The saturated `15 × 15` core `W` of `M_sS = U W Uᵀ` is positive definite over `ℚ`. -/
theorem saturated_W_posQ (h : QuotientSystem Q S) (U : Matrix (Fin 42) (Fin 15) ℤ)
    (V : Matrix (Fin 15) (Fin 42) ℤ) (W : Matrix (Fin 15) (Fin 15) ℤ)
    (hVU : V * U = 1) (hM : M_sS S = U * W * Uᵀ) (hWdet : W.det ≠ 0) : PosQ (toQ W) := by
  let sys := mkRank22System h
  obtain ⟨T, hT⟩ := rank22_integral_congr sys U V W hVU hM
  have hTq : toQ T * toQ sys.A * (toQ T)ᵀ =
      fromBlocks ((64 : ℚ) • 1) 0 0 ((4 : ℚ) • toQ W) := by
    have := congrArg (fun X => toQ X) hT
    simp only [toQ, Matrix.map_mul, ← transpose_map, fromBlocks_map] at this ⊢
    rw [this]
    ext (i | i) (j | j) <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, map_zero, map_mul, apply_ite (Int.castRingHom ℚ), map_ofNat]
  have hdet : (fromBlocks ((64 : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ)) 0 0 ((4 : ℚ) • toQ W)).det ≠ 0 := by
    rw [det_fromBlocks_zero₁₂, det_smul, det_one, mul_one, det_smul, Fintype.card_fin,
      Fintype.card_fin]
    have hWq : (toQ W).det = (W.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) W).symm
    rw [hWq]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (by exact_mod_cast hWdet))
  have hc : IsCongr (toQ sys.A) (fromBlocks ((64 : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ)) 0 0
      ((4 : ℚ) • toQ W)) :=
    isCongr_of_det (finSumFinEquiv (m := 7) (n := 15)).symm _ _ (toQ T) hTq hdet
  have h4W : PosQ ((4 : ℚ) • toQ W) := by
    have := ((rank22_posQ h sys).congr hc).submatrix (Sum.inr : Fin 15 → Fin 7 ⊕ Fin 15)
      Sum.inr_injective
    have e : (fromBlocks ((64 : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ)) 0 0
        ((4 : ℚ) • toQ W)).submatrix Sum.inr Sum.inr = (4 : ℚ) • toQ W := by
      ext i j; rfl
    rwa [e] at this
  intro v hv
  have := h4W v hv
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at this
  exact pos_of_mul_pos_right this (by norm_num)

/-- Every nonsingular `m`-pivot of `M_sS` with `m < 15` extends by `Fin.snoc` to a nonsingular
    `(m + 1)`-pivot. -/
theorem exists_pivot_succ_extension (h : QuotientSystem Q S) {m : ℕ} (hm : m < 15)
    (P : Fin m → Fin 42) (hD : ((M_sS S).submatrix P P).det ≠ 0) :
    ∃ x : Fin 42, ((M_sS S).submatrix (Fin.snoc P x) (Fin.snoc P x)).det ≠ 0 := by
  obtain ⟨U, V, W, hVU, hM, _, hWdet, _⟩ := msS_saturated_factor h
  have hWne : W.det ≠ 0 := by rw [hWdet]; positivity
  have hWpos : PosQ (toQ W) := saturated_W_posQ h U V W hVU hM hWne
  let Uq : Matrix (Fin 42) (Fin 15) ℚ := toQ U
  let Vq : Matrix (Fin 15) (Fin 42) ℚ := toQ V
  let Wq : Matrix (Fin 15) (Fin 15) ℚ := toQ W
  have hVUq : Vq * Uq = 1 := by
    simp only [Vq, Uq, toQ, ← Matrix.map_mul, hVU,
      Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)]
  let UP : Matrix (Fin m) (Fin 15) ℚ := Uq.submatrix P id
  let F0 : Matrix (Fin 15) (Fin 15) ℚ :=
    Matrix.of fun i j => if hi : (i : ℕ) < m then UP ⟨i, hi⟩ j else 0
  have hF0det : F0.det = 0 :=
    det_eq_zero_of_row_eq_zero (Fin.last 14) fun j => by
      simp only [F0, Matrix.of_apply, Fin.val_last]
      rw [dif_neg (by omega)]
  obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hF0det
  have hUPz : UP *ᵥ z = 0 := by
    funext i
    have hi := congrFun hz ⟨i.1, by omega⟩
    simp only [mulVec, dotProduct, F0, Matrix.of_apply, i.isLt, dite_true, Pi.zero_apply] at hi
    exact hi
  have hUz0 : Uq *ᵥ z ≠ 0 := by
    intro e
    apply hz0
    have : Vq *ᵥ (Uq *ᵥ z) = z := by rw [mulVec_mulVec, hVUq, one_mulVec]
    rw [← this, e, mulVec_zero]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hUz0
  refine ⟨x, ?_⟩
  let P' : Fin (m + 1) → Fin 42 := Fin.snoc P x
  let UP' : Matrix (Fin (m + 1)) (Fin 15) ℚ := Uq.submatrix P' id
  have hMsub : ∀ {k : ℕ} (R : Fin k → Fin 42),
      toQ ((M_sS S).submatrix R R) = (Uq.submatrix R id) * Wq * (Uq.submatrix R id)ᵀ := by
    intro k R
    have hZ : (M_sS S).submatrix R R = (U.submatrix R id) * W * (U.submatrix R id)ᵀ := by
      ext i j
      rw [submatrix_apply, hM, Matrix.mul_apply, Matrix.mul_apply]
      simp [Matrix.mul_apply]
    rw [hZ]
    ext i j
    simp [Uq, Wq, toQ, Matrix.mul_apply]
  have hPosP' : PosQ (toQ ((M_sS S).submatrix P' P')) := by
    intro v hv
    rw [hMsub P']
    have hquad : v ⬝ᵥ ((UP' * Wq * UP'ᵀ) *ᵥ v) = (UP'ᵀ *ᵥ v) ⬝ᵥ (Wq *ᵥ (UP'ᵀ *ᵥ v)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, ← mulVec_transpose]
    rw [hquad]
    refine hWpos (UP'ᵀ *ᵥ v) fun hzero => hv ?_
    have hrow : v ᵥ* UP' = 0 := by rwa [← mulVec_transpose]
    let v1 : Fin m → ℚ := fun i => v i.castSucc
    let c : ℚ := v (Fin.last m)
    have hsplit : ∀ j : Fin 15, (v1 ᵥ* UP) j + c * Uq x j = 0 := by
      intro j
      have hj := congrFun hrow j
      simp only [vecMul, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply] at hj
      have hcast : ∀ i : Fin m, UP' i.castSucc j = UP i j := fun i => by
        simp [UP', UP, P', Fin.snoc_castSucc]
      have hlast : UP' (Fin.last m) j = Uq x j := by
        simp [UP', P', Fin.snoc_last]
      simp only [hcast, hlast] at hj
      exact hj
    have hdot : (v1 ᵥ* UP) ⬝ᵥ z + c * (Uq *ᵥ z) x = 0 := by
      have h1 : ∑ j : Fin 15, ((v1 ᵥ* UP) j + c * Uq x j) * z j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hsplit j, zero_mul]
      simp only [add_mul, Finset.sum_add_distrib] at h1
      have h2 : ∑ j : Fin 15, c * Uq x j * z j = c * (Uq *ᵥ z) x := by
        rw [show (Uq *ᵥ z) x = ∑ j, Uq x j * z j from rfl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2] at h1
      exact h1
    rw [← dotProduct_mulVec, hUPz, dotProduct_zero, zero_add] at hdot
    have hc0 : c = 0 := (mul_eq_zero.mp hdot).resolve_right hx
    have hv1UP : v1 ᵥ* UP = 0 := by
      funext j
      have := hsplit j
      rwa [hc0, zero_mul, add_zero] at this
    have hv1M : v1 ᵥ* toQ ((M_sS S).submatrix P P) = 0 := by
      rw [hMsub P, Matrix.mul_assoc, ← vecMul_vecMul, hv1UP, zero_vecMul]
    have hDq : (toQ ((M_sS S).submatrix P P)).det ≠ 0 := by
      rw [show (toQ ((M_sS S).submatrix P P)).det = (((M_sS S).submatrix P P).det : ℚ) from
        (RingHom.map_det (Int.castRingHom ℚ) _).symm]
      exact_mod_cast hD
    have hv10 : v1 = 0 := by
      by_contra hne
      exact hDq (Matrix.exists_vecMul_eq_zero_iff.mp ⟨v1, hne, hv1M⟩)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hc0
    · exact congrFun hv10 j
  have hdetq := hPosP'.det_ne_zero
  rw [show (toQ ((M_sS S).submatrix P' P')).det = (((M_sS S).submatrix P' P').det : ℚ) from
    (RingHom.map_det (Int.castRingHom ℚ) _).symm] at hdetq
  exact_mod_cast hdetq

/-- Every nonsingular 13-pivot of `M_sS` extends to a nonsingular 14-pivot. -/
theorem exists_pivot14_extension (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hD : ((M_sS S).submatrix P P).det ≠ 0) :
    ∃ x : Fin 42, ((M_sS S).submatrix (Fin.snoc P x) (Fin.snoc P x)).det ≠ 0 :=
  exists_pivot_succ_extension h (by omega) P hD

/-! ## 4. Corank-2 (rank-13) W15 Hasse–Witt obstruction -/

/-- For every nonsingular 13-pivot `P`, `N ≅_ℚ I_7 ⊥ M_sS|_{P,P} ⊥ ⟨a, b⟩` with `a, b > 0` and
    `a * b ≡ det(M_sS|_{P,P})` modulo rational squares. -/
theorem rank22_congr_pivot13 (h : QuotientSystem Q S) (sys : Rank22System S)
    (P : Fin 13 → Fin 42) (hD : ((M_sS S).submatrix P P).det ≠ 0) :
    ∃ a b s : ℚ, 0 < a ∧ 0 < b ∧ s ≠ 0 ∧
      a * b = (((M_sS S).submatrix P P).det : ℚ) * s ^ 2 ∧
      IsCongr (toQ sys.A)
        (plusI7 (fromBlocks (toQ ((M_sS S).submatrix P P)) 0 0 (diagonal ![a, b]))) := by
  obtain ⟨x, hD14⟩ := exists_pivot14_extension h P hD
  let P14 : Fin 14 → Fin 42 := Fin.snoc P x
  let M14 : Matrix (Fin 14) (Fin 14) ℚ := toQ ((M_sS S).submatrix P14 P14)
  let M13 : Matrix (Fin 13) (Fin 13) ℚ := toQ ((M_sS S).submatrix P P)
  have hM14sub : M14.submatrix Fin.castSucc Fin.castSucc = M13 := by
    ext i j; simp [M14, M13, P14, toQ, Fin.snoc_castSucc]
  have hM14sym : M14ᵀ = M14 := by
    have hs : ((M_sS S).submatrix P14 P14)ᵀ = (M_sS S).submatrix P14 P14 := by
      rw [transpose_submatrix, M_sS_symm h]
    simp only [M14, toQ, ← transpose_map, hs]
  have hM13sym : M13ᵀ = M13 := by
    have hs : ((M_sS S).submatrix P P)ᵀ = (M_sS S).submatrix P P := by
      rw [transpose_submatrix, M_sS_symm h]
    simp only [M13, toQ, ← transpose_map, hs]
  have hcast : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℤ),
      (toQ X).det = (X.det : ℚ) := fun X => (RingHom.map_det (Int.castRingHom ℚ) X).symm
  have hD13q : M13.det ≠ 0 := by rw [hcast]; exact_mod_cast hD
  have hD14q : M14.det ≠ 0 := by rw [hcast]; exact_mod_cast hD14
  have hc14 := rank22_congr_pivot14 h sys P14 hD14
  have hM14pos : PosQ M14 := by
    have := ((rank22_posQ h sys).congr hc14).submatrix
      (fun i : Fin 14 => (Sum.inr (Sum.inl i) : Fin 7 ⊕ (Fin 14 ⊕ Fin 1)))
      (fun _ _ e => Sum.inl_injective (Sum.inr_injective e))
    exact this
  have hM13pos : PosQ M13 := hM14sub ▸ hM14pos.submatrix Fin.castSucc (Fin.castSucc_injective 13)
  have hD13pos : 0 < M13.det := posQ_det_pos hM13sym hM13pos
  have hD14pos : 0 < M14.det := posQ_det_pos hM14sym hM14pos
  let a : ℚ := M14.det / M13.det
  let b : ℚ := M14.det
  have ha : 0 < a := div_pos hD14pos hD13pos
  have hb : 0 < b := hD14pos
  have hs : a ≠ 0 := ha.ne'
  have hab : a * b = (((M_sS S).submatrix P P).det : ℚ) * a ^ 2 := by
    have hM13det : (((M_sS S).submatrix P P).det : ℚ) = M13.det := (hcast _).symm
    rw [hM13det]
    dsimp only [a, b]
    field_simp
  have hschur : IsCongr M14 (fromBlocks M13 0 0 (diagonal fun _ : Fin 1 => a)) := by
    have := isCongr_schur_last M14 hM14sym (hM14sub.symm ▸ hD13q) hD14q
    rwa [hM14sub] at this
  have hblk : IsCongr (fromBlocks M14 0 0 (diagonal fun _ : Fin 1 => b))
      (fromBlocks (fromBlocks M13 0 0 (diagonal fun _ : Fin 1 => a)) 0 0
        (diagonal fun _ : Fin 1 => b)) :=
    isCongr_fromBlocks_het hschur (isCongr_refl _)
  let e : Fin 13 ⊕ Fin 2 ≃ (Fin 13 ⊕ Fin 1) ⊕ Fin 1 :=
    (Equiv.sumCongr (Equiv.refl (Fin 13)) (finSumFinEquiv (m := 1) (n := 1)).symm).trans
      (Equiv.sumAssoc (Fin 13) (Fin 1) (Fin 1)).symm
  have hre : (fromBlocks (fromBlocks M13 0 0 (diagonal fun _ : Fin 1 => a)) 0 0
      (diagonal fun _ : Fin 1 => b)).submatrix e e =
      fromBlocks M13 0 0 (diagonal ![a, b]) := by
    have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
    have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
    ext (i | i) (j | j)
    · simp [e]
    · fin_cases j <;> simp [e, h0, h1]
    · fin_cases i <;> simp [e, h0, h1]
    · fin_cases i <;> fin_cases j <;> simp [e, h0, h1]
  have hassoc : IsCongr (fromBlocks (fromBlocks M13 0 0 (diagonal fun _ : Fin 1 => a)) 0 0
      (diagonal fun _ : Fin 1 => b)) (fromBlocks M13 0 0 (diagonal ![a, b])) :=
    hre ▸ isCongr_reindex _ e
  have hb_eq : (((M_sS S).submatrix P14 P14).det : ℚ) = b := (hcast _).symm
  rw [hb_eq] at hc14
  exact ⟨a, b, a, ha, hb, hs, hab, hc14.trans (hblk.trans hassoc).plusI7⟩

/-- **Corank 2, Bareiss leading-minors form.**
    For every `QuotientSystem Q S`, every nonsingular 13-pivot `P` of `M_sS` has all leading
    principal minors nonzero, and for every prime `p` such that `-D₁₃` is a `p`-adic square,
    `(∏_{1 ≤ k < 13} (D_k, -D_{k+1})_p) · (D₁₃, -1)_p = c_p(W15)`. -/
theorem pivot13_leadingMinors_hasse (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hD : ((M_sS S).submatrix P P).det ≠ 0) :
    (∀ k ≤ 13, leadingMinor (toQ ((M_sS S).submatrix P P)) k ≠ 0) ∧
      ∀ (p : ℕ) (hp : p.Prime),
        IsPadicSquare p hp (-leadingMinor (toQ ((M_sS S).submatrix P P)) 13) →
        (∏ k ∈ Finset.Ico 1 13,
            hilbertSym p hp (leadingMinor (toQ ((M_sS S).submatrix P P)) k)
              (-leadingMinor (toQ ((M_sS S).submatrix P P)) (k + 1))) *
          hilbertSym p hp (leadingMinor (toQ ((M_sS S).submatrix P P)) 13) (-1) = w15c p := by
  obtain ⟨x, hD14⟩ := exists_pivot14_extension h P hD
  let P14 : Fin 14 → Fin 42 := Fin.snoc P x
  let M14 : Matrix (Fin 14) (Fin 14) ℚ := toQ ((M_sS S).submatrix P14 P14)
  let M13 : Matrix (Fin 13) (Fin 13) ℚ := toQ ((M_sS S).submatrix P P)
  have hM14sub : M14.submatrix Fin.castSucc Fin.castSucc = M13 := by
    ext i j; simp [M14, M13, P14, toQ, Fin.snoc_castSucc]
  have hmin : ∀ k ≤ 13, leadingMinor M14 k = leadingMinor M13 k := fun k hk => by
    rw [← hM14sub, leadingMinor_castSucc M14 hk]
  obtain ⟨hm14, hhasse14⟩ := pivot14_leadingMinors_hasse h P14 hD14
  refine ⟨fun k hk => hmin k hk ▸ hm14 k (Nat.le_succ_of_le hk), fun p hp hsq => ?_⟩
  have h14 := hhasse14 p hp
  have hinc := hasse_incremental hp (leadingMinor M14) 12 (hm14 13 (by omega)) (hm14 14 le_rfl)
  change (∏ k ∈ Finset.Ico 1 14, hilbertSym p hp (leadingMinor M14 k) (-leadingMinor M14 (k + 1))) *
      hilbertSym p hp (leadingMinor M14 14) (-1) = w15c p at h14
  rw [hinc] at h14
  have h13eq : leadingMinor M14 13 = leadingMinor M13 13 := hmin 13 le_rfl
  rw [h13eq] at h14
  rw [hilbertSym_eq_one_of_isPadicSquare hp hsq (hm14 14 le_rfl), mul_one] at h14
  have hprod : ∏ k ∈ Finset.Ico 1 13, hilbertSym p hp (leadingMinor M14 k) (-leadingMinor M14 (k + 1)) =
      ∏ k ∈ Finset.Ico 1 13, hilbertSym p hp (leadingMinor M13 k) (-leadingMinor M13 (k + 1)) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [hmin k (by omega), hmin (k + 1) (by omega)]
  rwa [hprod] at h14

/-- **Corank 2, diagonal-form version.**
    For any rational diagonalisation `e` of a nonsingular 13-pivot `M_sS|_{P,P}` and any prime `p`
    such that `-det(M_sS|_{P,P})` is a `p`-adic square,
    `hasse_p(e) · (det(M_sS|_{P,P}), -1)_p = c_p(W15)`. -/
theorem pivot13_hasse (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hD : ((M_sS S).submatrix P P).det ≠ 0) (e : Fin 13 → ℚ)
    (he : IsCongr (toQ ((M_sS S).submatrix P P)) (diagonal e)) (p : ℕ) (hp : p.Prime)
    (hsq : IsPadicSquareInt p hp (-((M_sS S).submatrix P P).det)) :
    hasse p hp e * hilbertSym p hp (((M_sS S).submatrix P P).det : ℚ) (-1) = w15c p := by
  obtain ⟨hm, hbar⟩ := pivot13_leadingMinors_hasse h P hD
  have hsym : (toQ ((M_sS S).submatrix P P))ᵀ = toQ ((M_sS S).submatrix P P) := by
    have hs : ((M_sS S).submatrix P P)ᵀ = (M_sS S).submatrix P P := by
      rw [transpose_submatrix, M_sS_symm h]
    simp only [toQ, ← transpose_map, hs]
  have hdet : leadingMinor (toQ ((M_sS S).submatrix P P)) 13 =
      (((M_sS S).submatrix P P).det : ℚ) := by
    rw [leadingMinor_self]
    exact (RingHom.map_det (Int.castRingHom ℚ) _).symm
  have hsqq : IsPadicSquare p hp (-leadingMinor (toQ ((M_sS S).submatrix P P)) 13) := by
    rw [hdet, ← Int.cast_neg, isPadicSquare_intCast hp]
    exact hsq
  rw [hasse_of_isCongr_leadingMinors hp _ hsym hm he, ← hdet]
  exact hbar p hp hsqq

/-- **Corank 2, explicit `padicValInt` / `unitPart` form** (matching Note 84 §3.3 verbatim). -/
theorem pivot13_leadingMinors_hasse_explicit (h : QuotientSystem Q S) (P : Fin 13 → Fin 42)
    (hD : ((M_sS S).submatrix P P).det ≠ 0) (p : ℕ) (hp : p.Prime)
    (heven : Even (padicValInt p ((M_sS S).submatrix P P).det))
    (hunit : if p = 2 then unitPart 2 (-((M_sS S).submatrix P P).det) % 8 = 1
             else have : Fact p.Prime := ⟨hp⟩;
               legendreSym p (unitPart p (-((M_sS S).submatrix P P).det)) = 1) :
    (∏ k ∈ Finset.Ico 1 13,
        hilbertSym p hp (leadingMinor (toQ ((M_sS S).submatrix P P)) k)
          (-leadingMinor (toQ ((M_sS S).submatrix P P)) (k + 1))) *
      hilbertSym p hp (leadingMinor (toQ ((M_sS S).submatrix P P)) 13) (-1) = w15c p := by
  have : Fact p.Prime := ⟨hp⟩
  have hdet : leadingMinor (toQ ((M_sS S).submatrix P P)) 13 =
      (((M_sS S).submatrix P P).det : ℚ) := by
    rw [leadingMinor_self]
    exact (RingHom.map_det (Int.castRingHom ℚ) _).symm
  have hsq : IsPadicSquare p hp (-leadingMinor (toQ ((M_sS S).submatrix P P)) 13) := by
    rw [hdet, ← Int.cast_neg, isPadicSquare_intCast hp]
    refine ⟨neg_ne_zero.mpr hD, ?_, ?_⟩
    · rwa [padicValInt_neg_eq hp hD]
    · split_ifs at hunit ⊢ with h2
      · subst h2; exact hunit
      · exact hunit
  exact (pivot13_leadingMinors_hasse h P hD).2 p hp hsq

end HilbertWitt
end ConwayLattice

#print axioms ConwayLattice.HilbertWitt.padicValInt_neg_eq
#print axioms ConwayLattice.HilbertWitt.unitPart_neg_eq
#print axioms ConwayLattice.HilbertWitt.isPadicSquareInt_iff_exists
#print axioms ConwayLattice.HilbertWitt.isPadicSquareInt_neg_iff
#print axioms ConwayLattice.HilbertWitt.isPadicSquare_intCast
#print axioms ConwayLattice.HilbertWitt.isPadicSquareInt_mul_sq
#print axioms ConwayLattice.HilbertWitt.isPadicSquare_mul_sq
#print axioms ConwayLattice.HilbertWitt.hilInt_eq_one_of_isPadicSquareInt
#print axioms ConwayLattice.HilbertWitt.hilbertSym_eq_one_of_isPadicSquare
#print axioms ConwayLattice.HilbertWitt.hilbertSym_eq_one_of_isPadicSquare_right
#print axioms ConwayLattice.HilbertWitt.isPadicSquare_iff_forall_hilbertSym_eq_one
#print axioms ConwayLattice.HilbertWitt.hasse_corank_two
#print axioms ConwayLattice.HilbertWitt.hasse_corank_two_of_isPadicSquare
#print axioms ConwayLattice.HilbertWitt.saturated_W_posQ
#print axioms ConwayLattice.HilbertWitt.exists_pivot_succ_extension
#print axioms ConwayLattice.HilbertWitt.exists_pivot14_extension
#print axioms ConwayLattice.HilbertWitt.rank22_congr_pivot13
#print axioms ConwayLattice.HilbertWitt.pivot13_leadingMinors_hasse
#print axioms ConwayLattice.HilbertWitt.pivot13_hasse
#print axioms ConwayLattice.HilbertWitt.pivot13_leadingMinors_hasse_explicit
