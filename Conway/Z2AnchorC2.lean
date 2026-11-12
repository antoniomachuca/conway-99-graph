/-
  Anchor partner pairs of the hZ2 quotient system (problem C″, research note 69 §6).

  An anchor pair consists of orbits `o` on lines {i, j} and `w` on lines {i, k} with
  `Q o w = 2` (`AnchorPair`).  Everything is derived from the even part `EvenSys Q` of
  `h : QuotientSystem Q S` (`evenSys_of`, `anchorPair_of`); no hypothesis restates a
  conclusion.  Notation: eps z = E i z + E j z + E k z, D = {eps = 0} (`dD`),
  T = {eps = 2} (`dT`), cover c z = Q o z + Q w z.

  Status (2026-11-12).  All PROVED (choice-free); the `#print axioms` lines are at the end.
  - [propext]: `E_le1`, `Mq_lines`, `eps_le2`, `D_count`, `evenSys_of`, `AnchorPair.swap`,
    `anchorPair_of`.
  - [propext, Quot.sound]: `partner_unique`, `AnchorPair.line_zero` (F1),
    `AnchorPair.common_one` (F3), `AnchorPair.master` (master law on D), `AnchorPair.star`
    (identity (**)), `AnchorPair.lemma_A`, `AnchorPair.lemma_B`, `AnchorPair.T_sum_o`,
    `AnchorPair.D_sum_o`, `AnchorPair.D_sum_w`, `AnchorPair.cover_total` (= 12),
    `AnchorPair.double_cover` (= 1), `AnchorPair.uncovered_count` (= 1), and the helpers
    `sumFin_eq_of_le`, `master_pt`, `cover_pt`, `unc_pt`, `AnchorPair.cover_of_ge`,
    `AnchorPair.star_D`.
  C″ itself is PENDING: `CppKEmpty` is a definition of its K = ∅ case, and no theorem states
  it.  The module is not imported by `Conway.lean`; check it with
  `lake build Conway.Z2AnchorC2`.
-/
import Conway.Z2Quotient

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_split sumFin_le
  sumFin_elem_le)

namespace Z2AnchorC2
open Z2Quotient

/-! ## Kernel tables -/

theorem E_le1 : ∀ (v : Fin 7) (o : Fin 42), E v o ≤ 1 := by decide +kernel

theorem Mq_lines : ∀ (o : Fin 42) (i j : Fin 7), i ≠ j → E i o = 1 → E j o = 1 →
    ∀ x : Fin 42, Mq o x = E i x + E j x := by decide +kernel

theorem eps_le2 : ∀ (i j k : Fin 7), i ≠ j → i ≠ k → j ≠ k →
    ∀ z : Fin 42, E i z + E j z + E k z ≤ 2 := by decide +kernel

theorem D_count : ∀ (i j k : Fin 7), i ≠ j → i ≠ k → j ≠ k →
    sumFin (fun z : Fin 42 => if E i z + E j z + E k z = 0 then 1 else 0) = 12 := by
  decide +kernel

/-! ## Sums and pointwise arithmetic -/

theorem sumFin_eq_of_le {n : Nat} (f g : Fin n → Nat) (hle : ∀ z, f z ≤ g z)
    (hs : sumFin g ≤ sumFin f) (z : Fin n) : f z = g z := by
  have e : sumFin g = sumFin f + sumFin (fun x => g x - f x) := by
    rw [← sumFin_add]
    exact sumFin_congr (fun x => by have := hle x; omega)
  have h0 : g z - f z ≤ sumFin (fun x => g x - f x) := sumFin_elem_le (fun x => g x - f x) z
  have := hle z
  omega

theorem master_pt (e q : Nat) (he : e ≤ 2) :
    q + (if e = 2 then 1 else 0) * q = (if e = 0 then 1 else 0) * q + e * q := by
  have h : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases h with rfl | rfl | rfl
  · show q + 0 * q = 1 * q + 0 * q
    omega
  · show q + 0 * q = 0 * q + 1 * q
    omega
  · show q + 1 * q = 0 * q + 2 * q
    omega

theorem cover_pt (d a b : Nat) (hd : d ≤ 1) (ha : d = 1 → a ≤ 1) (hb : d = 1 → b ≤ 1) :
    d * (a + b) ≤ d + d * (a * b) := by
  have h : d = 0 ∨ d = 1 := by omega
  rcases h with rfl | rfl
  · omega
  · have ha' := ha rfl
    have hb' := hb rfl
    have h1 : a = 0 ∨ a = 1 := by omega
    have h2 : b = 0 ∨ b = 1 := by omega
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

theorem unc_pt (d a b : Nat) (hd : d ≤ 1) (ha : d = 1 → a ≤ 1) (hb : d = 1 → b ≤ 1) :
    d * (a + b) + (if d = 1 then (if a + b = 0 then 1 else 0) else 0) = d + d * (a * b) := by
  have h : d = 0 ∨ d = 1 := by omega
  rcases h with rfl | rfl
  · show 0 * (a + b) + 0 = 0 + 0 * (a * b)
    omega
  · have ha' := ha rfl
    have hb' := hb rfl
    have h1 : a = 0 ∨ a = 1 := by omega
    have h2 : b = 0 ∨ b = 1 := by omega
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

/-! ## The even system -/

/-- The even part of `QuotientSystem`. -/
def EvenSys (Q : Fin 42 → Fin 42 → Nat) : Prop :=
  (∀ o o', Q o o' ≤ 2) ∧ (∀ o, Q o o = 0) ∧ (∀ o o', Q o o' = Q o' o) ∧
  (∀ o, sumFin (fun w => Q o w) = 12) ∧
  (∀ o o', sumFin (fun w => Q o w * Q w o') + Q o o' + Mq o o' =
    (if o = o' then 12 else 0) + 4) ∧
  (∀ o (v : Fin 7), sumFin (fun w => E v w * Q o w) + 2 * E v o = 4)

theorem evenSys_of {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) : EvenSys Q :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- The partner (entry 2) of a row is unique. -/
theorem partner_unique {Q : Fin 42 → Fin 42 → Nat} (hs : EvenSys Q) (o w z : Fin 42)
    (hw : Q o w = 2) (hz : Q o z = 2) : z = w := by
  obtain ⟨hle, hdiag, hsym, hrow, hU, _⟩ := hs
  have h := hU o o
  rw [if_pos rfl, hdiag o, Mq_diag o] at h
  have e1 : sumFin (fun x => Q o x * Q x o) = sumFin (fun x => Q o x * Q o x) :=
    sumFin_congr (fun x => by rw [hsym x o])
  have e2 : sumFin (fun x => Q o x * Q o x) =
      sumFin (fun x => Q o x) + 2 * sumFin (fun x => if Q o x = 2 then 1 else 0) := by
    rw [← sumFin_mul_left, ← sumFin_add]
    exact sumFin_congr (fun x => sq_of_le_two _ (hle o x))
  have hr := hrow o
  have hc : sumFin (fun x => if Q o x = 2 then 1 else 0) = 1 := by omega
  if hne : z = w then exact hne
  else
    exfalso
    have := two_le_sum (fun x => if Q o x = 2 then 1 else 0) z w hne
    rw [if_pos hz, if_pos hw] at this
    omega

/-! ## Indicators of D and T -/

/-- 1 iff the orbit z meets none of the lines i, j, k. -/
def dD (i j k : Fin 7) (z : Fin 42) : Nat := if E i z + E j z + E k z = 0 then 1 else 0

/-- 1 iff the orbit z lies on two of the lines i, j, k. -/
def dT (i j k : Fin 7) (z : Fin 42) : Nat := if E i z + E j z + E k z = 2 then 1 else 0

theorem dD_eps {i j k : Fin 7} {z : Fin 42} (h : dD i j k z = 1) :
    E i z + E j z + E k z = 0 := by
  unfold dD at h
  if h0 : E i z + E j z + E k z = 0 then exact h0
  else
    rw [if_neg h0] at h
    exact absurd h (by decide)

theorem dD_le_one (i j k : Fin 7) (z : Fin 42) : dD i j k z ≤ 1 := by
  unfold dD
  if h0 : E i z + E j z + E k z = 0 then
    rw [if_pos h0]
    exact Nat.le_refl 1
  else
    rw [if_neg h0]
    exact Nat.zero_le 1

theorem dD_of_eps {i j k : Fin 7} {z : Fin 42} (h : E i z + E j z + E k z = 0) :
    dD i j k z = 1 := if_pos h

theorem dD_of_ne {i j k : Fin 7} {z : Fin 42} (h : ¬ E i z + E j z + E k z = 0) :
    dD i j k z = 0 := if_neg h

theorem dD_comm (i j k : Fin 7) (z : Fin 42) : dD i k j z = dD i j k z := by
  unfold dD
  if h : E i z + E j z + E k z = 0 then
    rw [if_pos h, if_pos (by omega)]
  else
    rw [if_neg h, if_neg (by omega)]

/-! ## Anchor pairs -/

/-- `o` on lines {i, j}, `w` on lines {i, k}, and `w` is the partner of `o`. -/
structure AnchorPair (Q : Fin 42 → Fin 42 → Nat) (o w : Fin 42) (i j k : Fin 7) : Prop where
  sys : EvenSys Q
  hp : Q o w = 2
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k
  hio : E i o = 1
  hjo : E j o = 1
  hiw : E i w = 1
  hkw : E k w = 1

namespace AnchorPair
variable {Q : Fin 42 → Fin 42 → Nat} {o w : Fin 42} {i j k : Fin 7}

theorem swap (A : AnchorPair Q o w i j k) : AnchorPair Q w o i k j :=
  { sys := A.sys, hp := by rw [A.sys.2.2.1 w o]; exact A.hp, hij := A.hik, hik := A.hij,
    hjk := fun e => A.hjk e.symm, hio := A.hiw, hjo := A.hkw, hiw := A.hio, hkw := A.hjo }

theorem Eko (A : AnchorPair Q o w i j k) : E k o = 0 := by
  have h := eps_le2 i j k A.hij A.hik A.hjk o
  have h1 := A.hio
  have h2 := A.hjo
  omega

theorem Ejw (A : AnchorPair Q o w i j k) : E j w = 0 := A.swap.Eko

theorem o_ne_w (A : AnchorPair Q o w i j k) : o ≠ w := by
  intro e
  have h := A.sys.2.1 o
  have hp := A.hp
  rw [← e] at hp
  omega

theorem Mq_o (A : AnchorPair Q o w i j k) (x : Fin 42) : Mq o x = E i x + E j x :=
  Mq_lines o i j A.hij A.hio A.hjo x

theorem Mq_w (A : AnchorPair Q o w i j k) (x : Fin 42) : Mq w x = E i x + E k x :=
  Mq_lines w i k A.hik A.hiw A.hkw x

theorem q_le_one (A : AnchorPair Q o w i j k) (z : Fin 42) (hz : z ≠ w) : Q o z ≤ 1 := by
  have h := A.sys.1 o z
  if h2 : Q o z = 2 then exact absurd (partner_unique A.sys o w z A.hp h2) hz
  else omega

/-- F1: `o` has no neighbour on line i other than its partner. -/
theorem line_zero (A : AnchorPair Q o w i j k) (z : Fin 42) (hE : E i z = 1) (hz : z ≠ w) :
    Q o z = 0 := by
  have h := A.sys.2.2.2.2.2 o i
  have hio := A.hio
  have h2 : E i z * Q o z + E i w * Q o w ≤ sumFin (fun x => E i x * Q o x) :=
    two_le_sum (fun x => E i x * Q o x) z w hz
  rw [hE, A.hiw, A.hp] at h2
  omega

/-- F3: `o` and `w` have exactly one common neighbour orbit, counted with multiplicity. -/
theorem common_one (A : AnchorPair Q o w i j k) : sumFin (fun z => Q o z * Q w z) = 1 := by
  have h := A.sys.2.2.2.2.1 o w
  rw [if_neg A.o_ne_w, A.hp, A.Mq_o w, A.hiw, A.Ejw] at h
  have e : sumFin (fun z => Q o z * Q z w) = sumFin (fun z => Q o z * Q w z) :=
    sumFin_congr (fun z => by rw [A.sys.2.2.1 z w])
  omega

theorem eps_sum (A : AnchorPair Q o w i j k) (x : Fin 42) :
    sumFin (fun z => (E i z + E j z + E k z) * Q x z) + 2 * (E i x + E j x + E k x) = 12 := by
  have hi := A.sys.2.2.2.2.2 x i
  have hj := A.sys.2.2.2.2.2 x j
  have hk := A.sys.2.2.2.2.2 x k
  have e : sumFin (fun z => (E i z + E j z + E k z) * Q x z) =
      sumFin (fun z => E i z * Q x z) + sumFin (fun z => E j z * Q x z) +
        sumFin (fun z => E k z * Q x z) := by
    rw [← sumFin_add, ← sumFin_add]
    exact sumFin_congr (fun z => by rw [Nat.add_mul, Nat.add_mul])
  omega

/-- Master law: for every orbit x, the D-sum of its row is the T-sum plus 2 eps x. -/
theorem master (A : AnchorPair Q o w i j k) (x : Fin 42) :
    sumFin (fun z => dD i j k z * Q x z) =
      sumFin (fun z => dT i j k z * Q x z) + 2 * (E i x + E j x + E k x) := by
  have h1 := A.eps_sum x
  have hr := A.sys.2.2.2.1 x
  have e : sumFin (fun z => Q x z) + sumFin (fun z => dT i j k z * Q x z) =
      sumFin (fun z => dD i j k z * Q x z) +
        sumFin (fun z => (E i z + E j z + E k z) * Q x z) := by
    rw [← sumFin_add, ← sumFin_add]
    exact sumFin_congr (fun z => master_pt _ _ (eps_le2 i j k A.hij A.hik A.hjk z))
  omega

theorem dT_w (A : AnchorPair Q o w i j k) : dT i j k w = 1 := by
  have h1 := A.hiw
  have h2 := A.hkw
  have h3 := A.Ejw
  exact if_pos (by omega)

theorem D_sum_o_ge (A : AnchorPair Q o w i j k) (G : Fin 42) (hj : E j G = 1)
    (hk : E k G = 1) : 6 + Q o G ≤ sumFin (fun z => dD i j k z * Q o z) := by
  have hm := A.master o
  have hio := A.hio
  have hjo := A.hjo
  have hko := A.Eko
  have hGw : G ≠ w := fun e => by
    have := A.Ejw
    rw [e] at hj
    omega
  have h2 : dT i j k G * Q o G + dT i j k w * Q o w ≤ sumFin (fun z => dT i j k z * Q o z) :=
    two_le_sum (fun z => dT i j k z * Q o z) G w hGw
  have eG : dT i j k G = 1 := by
    have := eps_le2 i j k A.hij A.hik A.hjk G
    exact if_pos (by omega)
  rw [eG, A.dT_w, A.hp] at h2
  omega

theorem D_sum_o_ge6 (A : AnchorPair Q o w i j k) :
    6 ≤ sumFin (fun z => dD i j k z * Q o z) := by
  have hm := A.master o
  have hio := A.hio
  have hjo := A.hjo
  have hko := A.Eko
  have h2 : dT i j k w * Q o w ≤ sumFin (fun z => dT i j k z * Q o z) :=
    sumFin_elem_le (fun z => dT i j k z * Q o z) w
  rw [A.dT_w, A.hp] at h2
  omega

theorem ne_w_of_D (A : AnchorPair Q o w i j k) {z : Fin 42} (h : dD i j k z = 1) : z ≠ w :=
  fun e => by
    have h0 := dD_eps h
    rw [e] at h0
    have := A.hiw
    omega

theorem ne_o_of_D (A : AnchorPair Q o w i j k) {z : Fin 42} (h : dD i j k z = 1) : z ≠ o :=
  fun e => by
    have h0 := dD_eps h
    rw [e] at h0
    have := A.hio
    omega

theorem cover_pt' (A : AnchorPair Q o w i j k) (z : Fin 42) :
    dD i j k z * (Q o z + Q w z) ≤ dD i j k z + dD i j k z * (Q o z * Q w z) :=
  cover_pt _ _ _ (dD_le_one i j k z) (fun h => A.q_le_one z (A.ne_w_of_D h))
    (fun h => A.swap.q_le_one z (A.ne_o_of_D h))

theorem dD_sum (A : AnchorPair Q o w i j k) :
    sumFin (fun z => dD i j k z + dD i j k z * (Q o z * Q w z)) =
      12 + sumFin (fun z => dD i j k z * (Q o z * Q w z)) := by
  have hc : sumFin (fun z => dD i j k z) = 12 := D_count i j k A.hij A.hik A.hjk
  rw [sumFin_add (fun z => dD i j k z) (fun z => dD i j k z * (Q o z * Q w z)), hc]

theorem cover_split (_A : AnchorPair Q o w i j k) :
    sumFin (fun z => dD i j k z * (Q o z + Q w z)) =
      sumFin (fun z => dD i j k z * Q o z) + sumFin (fun z => dD i j k z * Q w z) := by
  rw [← sumFin_add]
  exact sumFin_congr (fun z => Nat.mul_add _ _ _)

theorem D_sum_w_ge (A : AnchorPair Q o w i j k) (G : Fin 42) (hj : E j G = 1)
    (hk : E k G = 1) : 6 + Q w G ≤ sumFin (fun z => dD i j k z * Q w z) := by
  have h := A.swap.D_sum_o_ge G hk hj
  have t : sumFin (fun z => dD i k j z * Q w z) = sumFin (fun z => dD i j k z * Q w z) :=
    sumFin_congr (fun z => by rw [dD_comm])
  omega

theorem D_sum_w_ge6 (A : AnchorPair Q o w i j k) :
    6 ≤ sumFin (fun z => dD i j k z * Q w z) := by
  have h := A.swap.D_sum_o_ge6
  have t : sumFin (fun z => dD i k j z * Q w z) = sumFin (fun z => dD i j k z * Q w z) :=
    sumFin_congr (fun z => by rw [dD_comm])
  omega

theorem double_le (A : AnchorPair Q o w i j k) :
    sumFin (fun z => dD i j k z * (Q o z * Q w z)) ≤ 1 := by
  have h := A.common_one
  have hle : sumFin (fun z => dD i j k z * (Q o z * Q w z)) ≤ sumFin (fun z => Q o z * Q w z) :=
    sumFin_le (fun z => Nat.le_trans (Nat.mul_le_mul_right _ (dD_le_one i j k z))
      (Nat.le_of_eq (Nat.one_mul _)))
  omega

/-- If the covers of the D-orbits add up to at least 12 + (double covers in D), then every
    D-orbit is covered. -/
theorem cover_of_ge (A : AnchorPair Q o w i j k)
    (hge : 12 + sumFin (fun z => dD i j k z * (Q o z * Q w z)) ≤
      sumFin (fun z => dD i j k z * (Q o z + Q w z))) :
    ∀ z, dD i j k z ≤ Q o z + Q w z := by
  intro z
  have hs := A.dD_sum
  have heq : dD i j k z * (Q o z + Q w z) = dD i j k z + dD i j k z * (Q o z * Q w z) :=
    sumFin_eq_of_le (fun z => dD i j k z * (Q o z + Q w z))
      (fun z => dD i j k z + dD i j k z * (Q o z * Q w z)) A.cover_pt' (by omega) z
  have hd := dD_le_one i j k z
  have h01 : dD i j k z = 0 ∨ dD i j k z = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0]
    exact Nat.zero_le _
  · rw [h1] at heq ⊢
    omega

/-- Identity (**): the sum of (U) at (o, x) and (w, x). -/
theorem star (A : AnchorPair Q o w i j k) (x : Fin 42) (hxo : x ≠ o) (hxw : x ≠ w) :
    sumFin (fun z => (Q o z + Q w z) * Q z x) + (Q o x + Q w x) +
      (2 * E i x + E j x + E k x) = 8 := by
  have h1 := A.sys.2.2.2.2.1 o x
  have h2 := A.sys.2.2.2.2.1 w x
  rw [if_neg (fun e => hxo e.symm), A.Mq_o x] at h1
  rw [if_neg (fun e => hxw e.symm), A.Mq_w x] at h2
  have e : sumFin (fun z => (Q o z + Q w z) * Q z x) =
      sumFin (fun z => Q o z * Q z x) + sumFin (fun z => Q w z * Q z x) := by
    rw [← sumFin_add]
    exact sumFin_congr (fun z => Nat.add_mul _ _ _)
  omega

theorem star_pt (A : AnchorPair Q o w i j k) (hcov : ∀ z, dD i j k z ≤ Q o z + Q w z)
    (x z : Fin 42) :
    dD i j k z * Q x z +
        ((if z = o then 2 * Q o x else 0) + (if z = w then 2 * Q w x else 0)) ≤
      (Q o z + Q w z) * Q z x := by
  have hsym := A.sys.2.2.1
  if h1 : z = o then
    have hd : dD i j k z = 0 := by
      rw [h1]
      exact if_neg (by have := A.hio; omega)
    rw [hd, if_pos h1, if_neg (fun e => A.o_ne_w (h1.symm.trans e)), h1, A.sys.2.1 o,
      hsym w o, A.hp]
    omega
  else if h2 : z = w then
    have hd : dD i j k z = 0 := by
      rw [h2]
      exact if_neg (by have := A.hiw; omega)
    rw [hd, if_neg h1, if_pos h2, h2, A.sys.2.1 w, A.hp]
    omega
  else
    rw [if_neg h1, if_neg h2, hsym z x]
    have := Nat.mul_le_mul_right (Q x z) (hcov z)
    omega

/-- If every D-orbit is covered, the D-sum of the row of x is bounded by (**). -/
theorem star_D (A : AnchorPair Q o w i j k) (hcov : ∀ z, dD i j k z ≤ Q o z + Q w z)
    (x : Fin 42) (hxo : x ≠ o) (hxw : x ≠ w) :
    sumFin (fun z => dD i j k z * Q x z) + 3 * (Q o x + Q w x) +
      (2 * E i x + E j x + E k x) ≤ 8 := by
  have hs := A.star x hxo hxw
  have hle : sumFin (fun z => dD i j k z * Q x z +
        ((if z = o then 2 * Q o x else 0) + (if z = w then 2 * Q w x else 0))) ≤
      sumFin (fun z => (Q o z + Q w z) * Q z x) :=
    sumFin_le (fun z => A.star_pt hcov x z)
  have e : sumFin (fun z => dD i j k z * Q x z +
        ((if z = o then 2 * Q o x else 0) + (if z = w then 2 * Q w x else 0))) =
      sumFin (fun z => dD i j k z * Q x z) + (2 * Q o x + 2 * Q w x) := by
    have s1 : sumFin (fun z : Fin 42 => if z = o then 2 * Q o x else 0) = 2 * Q o x :=
      sumFin_eq_single o (fun _ => 2 * Q o x)
    have s2 : sumFin (fun z : Fin 42 => if z = w then 2 * Q w x else 0) = 2 * Q w x :=
      sumFin_eq_single w (fun _ => 2 * Q w x)
    rw [sumFin_add, sumFin_add, s1, s2]
  omega

/-- Lemma A: neither `o` nor `w` has a neighbour in an orbit on {j, k}. -/
theorem lemma_A (A : AnchorPair Q o w i j k) (G : Fin 42) (hj : E j G = 1) (hk : E k G = 1) :
    Q o G + Q w G = 0 := by
  if h0 : Q o G + Q w G = 0 then exact h0
  else
    exfalso
    have d1 := A.D_sum_o_ge G hj hk
    have d2 := A.D_sum_w_ge G hj hk
    have hsp := A.cover_split
    have hdb := A.double_le
    have hcov := A.cover_of_ge (by omega)
    have hko := A.Eko
    have hjw := A.Ejw
    have hGo : G ≠ o := fun e => by
      rw [e] at hk
      omega
    have hGw : G ≠ w := fun e => by
      rw [e] at hj
      omega
    have s := A.star_D hcov G hGo hGw
    have m := A.master G
    omega

/-- Lemma B: the common neighbour orbit of `o` and `w` meets none of the lines i, j, k. -/
theorem lemma_B (A : AnchorPair Q o w i j k) (C : Fin 42) (h1 : Q o C = 1) (h2 : Q w C = 1) :
    E i C + E j C + E k C = 0 := by
  if h0 : E i C + E j C + E k C = 0 then exact h0
  else
    exfalso
    have hCw : C ≠ w := fun e => by
      rw [e, A.sys.2.1 w] at h2
      exact absurd h2 (by decide)
    have hCo : C ≠ o := fun e => by
      rw [e, A.sys.2.1 o] at h1
      exact absurd h1 (by decide)
    have hEi : E i C = 0 := by
      have hle := E_le1 i C
      if h : E i C = 1 then
        have := A.line_zero C h hCw
        omega
      else omega
    have hP := A.common_one
    have hpt : sumFin (fun z => dD i j k z * (Q o z * Q w z) + (if z = C then 1 else 0)) ≤
        sumFin (fun z => Q o z * Q w z) :=
      sumFin_le (fun z => by
        if hz : z = C then
          rw [if_pos hz, hz, dD_of_ne h0, h1, h2]
          decide
        else
          rw [if_neg hz]
          have := Nat.mul_le_mul_right (Q o z * Q w z) (dD_le_one i j k z)
          omega)
    have e2 : sumFin (fun z => dD i j k z * (Q o z * Q w z) + (if z = C then 1 else 0)) =
        sumFin (fun z => dD i j k z * (Q o z * Q w z)) + 1 := by
      have s : sumFin (fun z : Fin 42 => if z = C then 1 else 0) = 1 :=
        sumFin_eq_single C (fun _ => 1)
      rw [sumFin_add, s]
    have d1 := A.D_sum_o_ge6
    have d2 := A.D_sum_w_ge6
    have hsp := A.cover_split
    have hcov := A.cover_of_ge (by omega)
    have s := A.star_D hcov C hCo hCw
    have m := A.master C
    omega

/-- A T-orbit other than the partner is not adjacent to `o`. -/
theorem T_zero (A : AnchorPair Q o w i j k) (z : Fin 42) (hT : E i z + E j z + E k z = 2)
    (hz : z ≠ w) : Q o z = 0 := by
  have hi := E_le1 i z
  have hj := E_le1 j z
  have hk := E_le1 k z
  if h : E i z = 1 then exact A.line_zero z h hz
  else
    have := A.lemma_A z (by omega) (by omega)
    omega

theorem T_sum_o (A : AnchorPair Q o w i j k) : sumFin (fun z => dT i j k z * Q o z) = 2 := by
  have e : sumFin (fun z => dT i j k z * Q o z) =
      sumFin (fun z : Fin 42 => if z = w then 2 else 0) :=
    sumFin_congr (fun z => by
      if hz : z = w then
        rw [if_pos hz, hz, A.dT_w, A.hp]
      else
        rw [if_neg hz]
        if hT : E i z + E j z + E k z = 2 then
          rw [A.T_zero z hT hz]
          exact Nat.mul_zero _
        else
          have : dT i j k z = 0 := if_neg hT
          rw [this]
          exact Nat.zero_mul _)
  have s : sumFin (fun z : Fin 42 => if z = w then 2 else 0) = 2 :=
    sumFin_eq_single w (fun _ => 2)
  rw [e, s]

/-- `o` has exactly 6 neighbours in D. -/
theorem D_sum_o (A : AnchorPair Q o w i j k) : sumFin (fun z => dD i j k z * Q o z) = 6 := by
  have hm := A.master o
  have ht := A.T_sum_o
  have hio := A.hio
  have hjo := A.hjo
  have hko := A.Eko
  omega

theorem D_sum_w (A : AnchorPair Q o w i j k) : sumFin (fun z => dD i j k z * Q w z) = 6 := by
  have h := A.swap.D_sum_o
  have t : sumFin (fun z => dD i k j z * Q w z) = sumFin (fun z => dD i j k z * Q w z) :=
    sumFin_congr (fun z => by rw [dD_comm])
  omega

/-- The covers of the 12 D-orbits add up to 12. -/
theorem cover_total (A : AnchorPair Q o w i j k) :
    sumFin (fun z => dD i j k z * (Q o z + Q w z)) = 12 := by
  have h1 := A.D_sum_o
  have h2 := A.D_sum_w
  have hsp := A.cover_split
  omega

/-- The doubly covered orbit lies in D. -/
theorem double_cover (A : AnchorPair Q o w i j k) :
    sumFin (fun z => dD i j k z * (Q o z * Q w z)) = 1 := by
  have h := A.common_one
  have e : sumFin (fun z => dD i j k z * (Q o z * Q w z)) = sumFin (fun z => Q o z * Q w z) :=
    sumFin_congr (fun z => by
      if ho : Q o z = 0 then
        rw [ho, Nat.zero_mul, Nat.mul_zero]
      else if hw : Q w z = 0 then
        rw [hw, Nat.mul_zero, Nat.mul_zero]
      else
        have hzw : z ≠ w := fun e => hw (by rw [e]; exact A.sys.2.1 w)
        have hzo : z ≠ o := fun e => ho (by rw [e]; exact A.sys.2.1 o)
        have l1 := A.q_le_one z hzw
        have l2 := A.swap.q_le_one z hzo
        have hd : dD i j k z = 1 := dD_of_eps (A.lemma_B z (by omega) (by omega))
        rw [hd, Nat.one_mul])
  omega

/-- Exactly one D-orbit is adjacent to neither `o` nor `w`. -/
theorem uncovered_count (A : AnchorPair Q o w i j k) :
    sumFin (fun z => if dD i j k z = 1 then (if Q o z + Q w z = 0 then 1 else 0) else 0) = 1 := by
  have hs := A.dD_sum
  have hc := A.cover_total
  have hd := A.double_cover
  have e : sumFin (fun z => dD i j k z * (Q o z + Q w z)) +
      sumFin (fun z => if dD i j k z = 1 then (if Q o z + Q w z = 0 then 1 else 0) else 0) =
      sumFin (fun z => dD i j k z + dD i j k z * (Q o z * Q w z)) := by
    rw [← sumFin_add]
    exact sumFin_congr (fun z => unc_pt _ _ _ (dD_le_one i j k z)
      (fun h => A.q_le_one z (A.ne_w_of_D h)) (fun h => A.swap.q_le_one z (A.ne_o_of_D h)))
  omega

end AnchorPair

/-! ## Statements from a quotient system -/

/-- An anchor pair of a quotient system. -/
theorem anchorPair_of {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {o w : Fin 42} {i j k : Fin 7} (hp : Q o w = 2)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hio : E i o = 1) (hjo : E j o = 1)
    (hiw : E i w = 1) (hkw : E k w = 1) : AnchorPair Q o w i j k :=
  ⟨evenSys_of h, hp, hij, hik, hjk, hio, hjo, hiw, hkw⟩

/-- Problem C'' for K = ∅ (PENDING; this is a definition, nothing here proves it): in a quotient
    system with no mate partners, no partner pair shares exactly one line. -/
def CppKEmpty : Prop :=
  ∀ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int), QuotientSystem Q S →
    (∀ a b : Fin 42, Mq a b = 2 → Q a b ≠ 2) → ∀ o w : Fin 42, Q o w = 2 → Mq o w ≠ 1

#print axioms E_le1
#print axioms Mq_lines
#print axioms eps_le2
#print axioms D_count
#print axioms sumFin_eq_of_le
#print axioms master_pt
#print axioms cover_pt
#print axioms unc_pt
#print axioms evenSys_of
#print axioms partner_unique
#print axioms AnchorPair.swap
#print axioms AnchorPair.line_zero
#print axioms AnchorPair.common_one
#print axioms AnchorPair.master
#print axioms AnchorPair.star
#print axioms AnchorPair.cover_of_ge
#print axioms AnchorPair.star_D
#print axioms AnchorPair.lemma_A
#print axioms AnchorPair.lemma_B
#print axioms AnchorPair.T_sum_o
#print axioms AnchorPair.D_sum_o
#print axioms AnchorPair.D_sum_w
#print axioms AnchorPair.cover_total
#print axioms AnchorPair.double_cover
#print axioms AnchorPair.uncovered_count
#print axioms anchorPair_of

end Z2AnchorC2
end Matrix99
