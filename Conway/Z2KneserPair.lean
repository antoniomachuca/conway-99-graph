/-
  Kneser partner pairs of the hZ2 quotient system (Phase 2, 2026-11-13).

  Status (2026-11-13).  All 76 theorems PROVED (choice-free): each axiom set is [propext] or
  [propext, Quot.sound] (checked for every theorem; the `#print axioms` lines at the end cover
  the main ones).

  A Kneser pair consists of orbits `o` on lines {i, j} and `w` on lines {k, l}, with i, j, k, l
  distinct and `Q o w = 2` (`KneserPair`).  The even-part statements are derived from
  `EvenSys Q` (the first six conjuncts of `QuotientSystem Q S`, `Z2AnchorC2.evenSys_of`); the
  odd-part statements take `h : QuotientSystem Q S`.  No hypothesis restates a conclusion.

  Notation: eps z = E i z + E j z + E k z + E l z (`eps4`), D = {eps = 0} (`dD4`, 6 orbits),
  T = {eps = 2} (`dT4`, 12 orbits), mid = {eps = 1} (`dM4`, 24 orbits).

  The all-Kneser statement (no quotient system has only Kneser partners) is NOT proved here;
  `AllKneserImpossible` is a definition of that target and no theorem states it.
-/
import Conway.Z2AnchorC2
import Conway.Z2QuotientMate
import Conway.Z2QuotientSpectrum

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_split sumFin_le
  sumFin_elem_le)

namespace Z2KneserPair
open Z2Quotient Z2AnchorC2

/-! ## Kernel tables -/

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem D4_count : ∀ (i j k l : Fin 7), i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    sumFin (fun z : Fin 42 => if E i z + E j z + E k z + E l z = 0 then 1 else 0) = 6 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem midLine_count : ∀ (i j k l : Fin 7), i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    sumFin (fun z : Fin 42 =>
      E j z * (if E i z + E j z + E k z + E l z = 1 then 1 else 0)) = 6 := by
  decide +kernel

theorem G_disjoint : ∀ (o w : Fin 42), Mq o w = 0 → G o w = 0 := by decide +kernel

theorem Mq_two_lines : ∀ (a x : Fin 42), Mq a x = 2 → ∀ v : Fin 7, E v a = 1 → E v x = 1 := by
  decide +kernel

theorem g_pm : ∀ (v : Fin 7) (z : Fin 42), E v z = 1 → g v z = 1 ∨ g v z = -1 := by
  decide +kernel

theorem g_zero : ∀ (v : Fin 7) (z : Fin 42), E v z = 0 → g v z = 0 := by decide +kernel

theorem G_one_line : ∀ (o a : Fin 42), Mq o a = 1 → ∀ i : Fin 7, E i o = 1 → E i a = 1 →
    G o a = g i o * g i a := by decide +kernel

/-! ## Pointwise arithmetic -/

theorem eps4_le2 (i j k l : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) (z : Fin 42) : E i z + E j z + E k z + E l z ≤ 2 := by
  have h1 := eps_le2 i j k hij hik hjk z
  have h2 := eps_le2 i j l hij hil hjl z
  have h3 := eps_le2 i k l hik hil hkl z
  have h4 := eps_le2 j k l hjk hjl hkl z
  omega

/-- q + [e = 2] q = [e = 0] q + e q for e ≤ 2 (same as `master_pt`). -/
theorem split3_pt (e q : Nat) (he : e ≤ 2) :
    q = (if e = 0 then 1 else 0) * q + (if e = 1 then 1 else 0) * q +
      (if e = 2 then 1 else 0) * q := by
  have h : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases h with rfl | rfl | rfl
  · show q = 1 * q + 0 * q + 0 * q
    omega
  · show q = 0 * q + 1 * q + 0 * q
    omega
  · show q = 0 * q + 0 * q + 1 * q
    omega

/-- Three pairwise exclusive 0/1 values add up to at most 1. -/
theorem excl3 (a b c : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hab : a * b = 0)
    (hac : a * c = 0) (hbc : b * c = 0) : a + b + c ≤ 1 := by
  have h1 : a = 0 ∨ a = 1 := by omega
  have h2 : b = 0 ∨ b = 1 := by omega
  have h3 : c = 0 ∨ c = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    first | decide | exact absurd hab (by decide) | exact absurd hac (by decide) |
      exact absurd hbc (by decide)

theorem mul_eq_zero_of_le_one (a b : Nat) (ha : a ≤ 1) (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  have h1 : a = 0 ∨ a = 1 := by omega
  rcases h1 with e | e
  · exact Or.inl e
  · rw [e, Nat.one_mul] at h
    exact Or.inr h

/-- Two exclusive-with-c values: a + b + c ≤ 1 + a b. -/
theorem cov3 (a b c : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hac : a * c = 0)
    (hbc : b * c = 0) : a + b + c ≤ 1 + a * b := by
  have h1 : a = 0 ∨ a = 1 := by omega
  have h2 : b = 0 ∨ b = 1 := by omega
  have h3 : c = 0 ∨ c = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    first | decide | exact absurd hac (by decide) | exact absurd hbc (by decide)

theorem sum3 {n : Nat} (a b c : Fin n → Nat) :
    sumFin (fun z => a z + b z + c z) = sumFin a + sumFin b + sumFin c := by
  have h1 : sumFin (fun z => a z + b z + c z) = sumFin (fun z => a z + b z) + sumFin c :=
    sumFin_add (fun z => a z + b z) c
  have h2 : sumFin (fun z => a z + b z) = sumFin a + sumFin b := sumFin_add a b
  omega

/-- If one term already exhausts the sum, every other term is 0. -/
theorem tight1 {n : Nat} (f : Fin n → Nat) (a : Fin n) (va : Nat) (ha : va ≤ f a)
    (hs : sumFin f ≤ va) (z : Fin n) (hza : z ≠ a) : f z = 0 := by
  have hle : ∀ t, (if t = a then va else 0) ≤ f t := by
    intro t
    if h1 : t = a then
      rw [if_pos h1, h1]
      exact ha
    else
      rw [if_neg h1]
      exact Nat.zero_le _
  have s1 : sumFin (fun t : Fin n => if t = a then va else 0) = va :=
    sumFin_eq_single a (fun _ => va)
  have key : (if z = a then va else 0) = f z :=
    sumFin_eq_of_le (fun t => if t = a then va else 0) f hle (by omega) z
  rw [if_neg hza] at key
  omega

/-- If two distinct terms already exhaust the sum, every other term is 0. -/
theorem tight2 {n : Nat} (f : Fin n → Nat) (a b : Fin n) (hab : a ≠ b) (va vb : Nat)
    (ha : va ≤ f a) (hb : vb ≤ f b) (hs : sumFin f ≤ va + vb) (z : Fin n) (hza : z ≠ a)
    (hzb : z ≠ b) : f z = 0 := by
  have hle : ∀ t, (if t = a then va else 0) + (if t = b then vb else 0) ≤ f t := by
    intro t
    if h1 : t = a then
      rw [if_pos h1, if_neg (show ¬ t = b from fun e => hab (h1.symm.trans e)), h1]
      omega
    else if h2 : t = b then
      rw [if_neg h1, if_pos h2, h2]
      omega
    else
      rw [if_neg h1, if_neg h2]
      omega
  have s1 : sumFin (fun t : Fin n => if t = a then va else 0) = va :=
    sumFin_eq_single a (fun _ => va)
  have s2 : sumFin (fun t : Fin n => if t = b then vb else 0) = vb :=
    sumFin_eq_single b (fun _ => vb)
  have hsum : sumFin (fun t => (if t = a then va else 0) + (if t = b then vb else 0)) =
      va + vb := by
    have h := sumFin_add (fun t : Fin n => if t = a then va else 0)
      (fun t : Fin n => if t = b then vb else 0)
    omega
  have key : (if z = a then va else 0) + (if z = b then vb else 0) = f z :=
    sumFin_eq_of_le (fun t => (if t = a then va else 0) + (if t = b then vb else 0)) f hle
      (by omega) z
  rw [if_neg hza, if_neg hzb] at key
  omega

/-- A line sum restricted to the orbits that meet exactly one of the four lines. -/
theorem line_mid_pt (ej dm q : Nat) (hej : ej ≤ 1) (hdm : dm ≤ 1)
    (h : ej = 1 → dm = 0 → q = 0) : ej * q = ej * dm * q := by
  have h1 : ej = 0 ∨ ej = 1 := by omega
  have h2 : dm = 0 ∨ dm = 1 := by omega
  rcases h1 with rfl | rfl
  · omega
  · rcases h2 with rfl | rfl
    · have hq := h rfl rfl
      omega
    · omega

theorem mid3_pt (e s a b c : Nat) (he : e ≤ 1) (hs : s ≤ 1)
    (h : e = 1 → s = 1 → a + b + c ≤ 1) : e * s * a + e * s * b + e * s * c ≤ e * s := by
  have h1 : e = 0 ∨ e = 1 := by omega
  have h2 : s = 0 ∨ s = 1 := by omega
  rcases h1 with rfl | rfl
  · rcases h2 with rfl | rfl <;> omega
  · rcases h2 with rfl | rfl
    · omega
    · have h3 := h rfl rfl
      omega

/-! ## Indicators -/

def eps4 (i j k l : Fin 7) (z : Fin 42) : Nat := E i z + E j z + E k z + E l z

/-- 1 iff the orbit z meets none of the lines i, j, k, l. -/
def dD4 (i j k l : Fin 7) (z : Fin 42) : Nat := if eps4 i j k l z = 0 then 1 else 0

/-- 1 iff the orbit z lies on two of the lines i, j, k, l. -/
def dT4 (i j k l : Fin 7) (z : Fin 42) : Nat := if eps4 i j k l z = 2 then 1 else 0

/-- 1 iff the orbit z lies on exactly one of the lines i, j, k, l. -/
def dM4 (i j k l : Fin 7) (z : Fin 42) : Nat := if eps4 i j k l z = 1 then 1 else 0

theorem dD4_le_one (i j k l : Fin 7) (z : Fin 42) : dD4 i j k l z ≤ 1 := by
  unfold dD4
  if h0 : eps4 i j k l z = 0 then
    rw [if_pos h0]
    exact Nat.le_refl 1
  else
    rw [if_neg h0]
    exact Nat.zero_le 1

theorem dM4_le_one (i j k l : Fin 7) (z : Fin 42) : dM4 i j k l z ≤ 1 := by
  unfold dM4
  if h0 : eps4 i j k l z = 1 then
    rw [if_pos h0]
    exact Nat.le_refl 1
  else
    rw [if_neg h0]
    exact Nat.zero_le 1

theorem dT4_le_one (i j k l : Fin 7) (z : Fin 42) : dT4 i j k l z ≤ 1 := by
  unfold dT4
  if h0 : eps4 i j k l z = 2 then
    rw [if_pos h0]
    exact Nat.le_refl 1
  else
    rw [if_neg h0]
    exact Nat.zero_le 1

theorem dD4_eps {i j k l : Fin 7} {z : Fin 42} (h : dD4 i j k l z = 1) : eps4 i j k l z = 0 := by
  unfold dD4 at h
  if h0 : eps4 i j k l z = 0 then exact h0
  else
    rw [if_neg h0] at h
    exact absurd h (by decide)

theorem dT4_eps {i j k l : Fin 7} {z : Fin 42} (h : dT4 i j k l z = 1) : eps4 i j k l z = 2 := by
  unfold dT4 at h
  if h0 : eps4 i j k l z = 2 then exact h0
  else
    rw [if_neg h0] at h
    exact absurd h (by decide)

theorem dM4_eps {i j k l : Fin 7} {z : Fin 42} (h : dM4 i j k l z = 1) : eps4 i j k l z = 1 := by
  unfold dM4 at h
  if h0 : eps4 i j k l z = 1 then exact h0
  else
    rw [if_neg h0] at h
    exact absurd h (by decide)

theorem le_one_cases (d : Nat) (h : d ≤ 1) : d = 0 ∨ d = 1 := by omega

theorem eps4_comm (i j k l : Fin 7) (z : Fin 42) : eps4 k l i j z = eps4 i j k l z := by
  unfold eps4
  omega

theorem dD4_comm (i j k l : Fin 7) (z : Fin 42) : dD4 k l i j z = dD4 i j k l z := by
  unfold dD4
  rw [eps4_comm]

theorem dT4_comm (i j k l : Fin 7) (z : Fin 42) : dT4 k l i j z = dT4 i j k l z := by
  unfold dT4
  rw [eps4_comm]

theorem dDM_le (i j k l : Fin 7) (z : Fin 42) : dD4 i j k l z + dM4 i j k l z ≤ 1 := by
  have hD : dD4 i j k l z = if eps4 i j k l z = 0 then 1 else 0 := rfl
  have hM : dM4 i j k l z = if eps4 i j k l z = 1 then 1 else 0 := rfl
  if h0 : eps4 i j k l z = 0 then
    rw [if_pos h0] at hD
    rw [if_neg (show ¬ eps4 i j k l z = 1 by omega)] at hM
    omega
  else
    rw [if_neg h0] at hD
    have := dM4_le_one i j k l z
    omega

/-! ## Existence of the partner, from the even part -/

theorem n2_one_even {Q : Fin 42 → Fin 42 → Nat} (hs : EvenSys Q) (o : Fin 42) :
    sumFin (fun x => if Q o x = 2 then 1 else 0) = 1 := by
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
  omega

theorem exists_partner {Q : Fin 42 → Fin 42 → Nat} (hs : EvenSys Q) (o : Fin 42) :
    ∃ w, Q o w = 2 := by
  have hc := n2_one_even hs o
  cases e : (List.finRange 42).find? (fun w => decide (Q o w = 2)) with
  | none =>
    exfalso
    have hall := List.find?_eq_none.mp e
    have hz : sumFin (fun w => if Q o w = 2 then 1 else 0) = 0 := by
      have h0 : sumFin (fun w => if Q o w = 2 then 1 else 0) =
          sumFin (fun _ : Fin 42 => 0) := by
        apply sumFin_congr
        intro w
        have hn : ¬ Q o w = 2 := fun hq =>
          hall w (List.mem_finRange w) (decide_eq_true hq)
        rw [if_neg hn]
      rw [h0]
      decide
    omega
  | some w =>
    exact ⟨w, of_decide_eq_true
      (List.find?_some (p := fun u => decide (Q o u = 2)) e)⟩

/-- If the partner `x` of `a` shares the line `v` with `a`, then `a` has no other neighbour
    orbit on the line `v` (the own-line sum 2 is used up by the partner). -/
theorem K_line_free {Q : Fin 42 → Fin 42 → Nat} (hs : EvenSys Q) (a x : Fin 42)
    (hx : Q a x = 2) (v : Fin 7) (hva : E v a = 1) (hvx : E v x = 1) (z : Fin 42) (hz : z ≠ x)
    (hvz : E v z = 1) : Q a z = 0 := by
  have hl := hs.2.2.2.2.2 a v
  have c : E v x * Q a x = 1 * 2 := by rw [hvx, hx]
  have h0 : E v z * Q a z = 0 :=
    tight1 (fun z => E v z * Q a z) x 2 (by show 2 ≤ E v x * Q a x; omega) (by omega) z hz
  rw [hvz] at h0
  omega

/-! ## Kneser pairs -/

/-- `o` on lines {i, j}, `w` on lines {k, l}, the four lines distinct, and `w` is the partner
    of `o`. -/
structure KneserPair (Q : Fin 42 → Fin 42 → Nat) (o w : Fin 42) (i j k l : Fin 7) : Prop where
  sys : EvenSys Q
  hp : Q o w = 2
  hij : i ≠ j
  hik : i ≠ k
  hil : i ≠ l
  hjk : j ≠ k
  hjl : j ≠ l
  hkl : k ≠ l
  hio : E i o = 1
  hjo : E j o = 1
  hkw : E k w = 1
  hlw : E l w = 1

namespace KneserPair
variable {Q : Fin 42 → Fin 42 → Nat} {o w : Fin 42} {i j k l : Fin 7}

theorem swap (A : KneserPair Q o w i j k l) : KneserPair Q w o k l i j :=
  { sys := A.sys, hp := by rw [A.sys.2.2.1 w o]; exact A.hp, hij := A.hkl,
    hik := fun e => A.hik e.symm, hil := fun e => A.hjk e.symm, hjk := fun e => A.hil e.symm,
    hjl := fun e => A.hjl e.symm, hkl := A.hij, hio := A.hkw, hjo := A.hlw, hkw := A.hio,
    hlw := A.hjo }

theorem flipL (A : KneserPair Q o w i j k l) : KneserPair Q o w j i k l :=
  { sys := A.sys, hp := A.hp, hij := fun e => A.hij e.symm, hik := A.hjk, hil := A.hjl,
    hjk := A.hik, hjl := A.hil, hkl := A.hkl, hio := A.hjo, hjo := A.hio, hkw := A.hkw,
    hlw := A.hlw }

theorem flipR (A : KneserPair Q o w i j k l) : KneserPair Q o w i j l k :=
  { sys := A.sys, hp := A.hp, hij := A.hij, hik := A.hil, hil := A.hik, hjk := A.hjl,
    hjl := A.hjk, hkl := fun e => A.hkl e.symm, hio := A.hio, hjo := A.hjo, hkw := A.hlw,
    hlw := A.hkw }

theorem eps_le (A : KneserPair Q o w i j k l) (z : Fin 42) : eps4 i j k l z ≤ 2 :=
  eps4_le2 i j k l A.hij A.hik A.hil A.hjk A.hjl A.hkl z

theorem Eko (A : KneserPair Q o w i j k l) : E k o = 0 := by
  have h := A.eps_le o
  unfold eps4 at h
  have h1 := A.hio
  have h2 := A.hjo
  omega

theorem Elo (A : KneserPair Q o w i j k l) : E l o = 0 := A.flipR.Eko

theorem Eiw (A : KneserPair Q o w i j k l) : E i w = 0 := A.swap.Eko

theorem Ejw (A : KneserPair Q o w i j k l) : E j w = 0 := A.swap.Elo

theorem eps_o (A : KneserPair Q o w i j k l) : eps4 i j k l o = 2 := by
  unfold eps4
  rw [A.hio, A.hjo, A.Eko, A.Elo]

theorem eps_w (A : KneserPair Q o w i j k l) : eps4 i j k l w = 2 := by
  unfold eps4
  rw [A.Eiw, A.Ejw, A.hkw, A.hlw]

theorem o_ne_w (A : KneserPair Q o w i j k l) : o ≠ w := by
  intro e
  have h := A.sys.2.1 o
  have hp := A.hp
  rw [← e] at hp
  omega

theorem Mq_o (A : KneserPair Q o w i j k l) (x : Fin 42) : Mq o x = E i x + E j x :=
  Mq_lines o i j A.hij A.hio A.hjo x

theorem Mq_w (A : KneserPair Q o w i j k l) (x : Fin 42) : Mq w x = E k x + E l x :=
  Mq_lines w k l A.hkl A.hkw A.hlw x

/-- The pair is of Kneser type: the two bases are disjoint. -/
theorem Mq_ow (A : KneserPair Q o w i j k l) : Mq o w = 0 := by
  rw [A.Mq_o w, A.Eiw, A.Ejw]

theorem q_le_one (A : KneserPair Q o w i j k l) (z : Fin 42) (hz : z ≠ w) : Q o z ≤ 1 := by
  have h := A.sys.1 o z
  if h2 : Q o z = 2 then exact absurd (partner_unique A.sys o w z A.hp h2) hz
  else omega

theorem qw_le_one (A : KneserPair Q o w i j k l) (z : Fin 42) (hz : z ≠ o) : Q w z ≤ 1 :=
  A.swap.q_le_one z hz

/-- K1: `o` and `w` have exactly two common neighbour orbits, counted with multiplicity. -/
theorem common_two (A : KneserPair Q o w i j k l) : sumFin (fun z => Q o z * Q w z) = 2 := by
  have h := A.sys.2.2.2.2.1 o w
  rw [if_neg A.o_ne_w, A.hp, A.Mq_ow] at h
  have e : sumFin (fun z => Q o z * Q z w) = sumFin (fun z => Q o z * Q w z) :=
    sumFin_congr (fun z => by rw [A.sys.2.2.1 z w])
  omega

/-- The product Q o z * Q w z is the indicator of "z is adjacent to both". -/
theorem prod_ind (A : KneserPair Q o w i j k l) (z : Fin 42) :
    Q o z * Q w z = if Q o z = 1 then (if Q w z = 1 then 1 else 0) else 0 := by
  if hzo : z = o then
    rw [hzo, A.sys.2.1 o, Nat.zero_mul, if_neg (by decide)]
  else if hzw : z = w then
    rw [hzw, A.sys.2.1 w, Nat.mul_zero, A.hp, if_neg (by decide)]
  else
    have l1 := A.q_le_one z hzw
    have l2 := A.qw_le_one z hzo
    have c1 := le_one_cases _ l1
    have c2 := le_one_cases _ l2
    rcases c1 with e1 | e1 <;> rcases c2 with e2 | e2 <;> rw [e1, e2] <;> decide

/-- K1': exactly two orbits are adjacent to both `o` and `w` (the apex orbits). -/
theorem apex_count (A : KneserPair Q o w i j k l) :
    sumFin (fun z => if Q o z = 1 then (if Q w z = 1 then 1 else 0) else 0) = 2 := by
  have h := A.common_two
  have e : sumFin (fun z => Q o z * Q w z) =
      sumFin (fun z => if Q o z = 1 then (if Q w z = 1 then 1 else 0) else 0) :=
    sumFin_congr (fun z => A.prod_ind z)
  omega

/-- K2: line sums of the row of `o`. -/
theorem line_own (A : KneserPair Q o w i j k l) : sumFin (fun z => E i z * Q o z) = 2 := by
  have h := A.sys.2.2.2.2.2 o i
  have h1 := A.hio
  omega

theorem line_other (A : KneserPair Q o w i j k l) (v : Fin 7) (hv : E v o = 0) :
    sumFin (fun z => E v z * Q o z) = 4 := by
  have h := A.sys.2.2.2.2.2 o v
  omega

theorem eps_sum (A : KneserPair Q o w i j k l) (x : Fin 42) :
    sumFin (fun z => eps4 i j k l z * Q x z) + 2 * eps4 i j k l x = 16 := by
  have hi := A.sys.2.2.2.2.2 x i
  have hj := A.sys.2.2.2.2.2 x j
  have hk := A.sys.2.2.2.2.2 x k
  have hl := A.sys.2.2.2.2.2 x l
  have e : sumFin (fun z => eps4 i j k l z * Q x z) =
      sumFin (fun z => E i z * Q x z) + sumFin (fun z => E j z * Q x z) +
        sumFin (fun z => E k z * Q x z) + sumFin (fun z => E l z * Q x z) := by
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    exact sumFin_congr (fun z => by
      unfold eps4
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul])
  unfold eps4 at e ⊢
  omega

/-- K3 (master law): for every orbit x, (D-sum of its row) + 4 = (T-sum) + 2 eps x. -/
theorem master (A : KneserPair Q o w i j k l) (x : Fin 42) :
    sumFin (fun z => dD4 i j k l z * Q x z) + 4 =
      sumFin (fun z => dT4 i j k l z * Q x z) + 2 * eps4 i j k l x := by
  have h1 := A.eps_sum x
  have hr := A.sys.2.2.2.1 x
  have e : sumFin (fun z => Q x z) + sumFin (fun z => dT4 i j k l z * Q x z) =
      sumFin (fun z => dD4 i j k l z * Q x z) +
        sumFin (fun z => eps4 i j k l z * Q x z) := by
    rw [← sumFin_add, ← sumFin_add]
    exact sumFin_congr (fun z => master_pt _ _ (A.eps_le z))
  omega

/-- For `o` itself the D-sum equals the T-sum. -/
theorem master_o (A : KneserPair Q o w i j k l) :
    sumFin (fun z => dD4 i j k l z * Q o z) = sumFin (fun z => dT4 i j k l z * Q o z) := by
  have h := A.master o
  rw [A.eps_o] at h
  omega

theorem dT4_w (A : KneserPair Q o w i j k l) : dT4 i j k l w = 1 := if_pos A.eps_w

theorem dT4_o (A : KneserPair Q o w i j k l) : dT4 i j k l o = 1 := if_pos A.eps_o

/-- K4 (identity (**) for a Kneser pair): the sum of (U) at (o, x) and (w, x). -/
theorem star (A : KneserPair Q o w i j k l) (x : Fin 42) (hxo : x ≠ o) (hxw : x ≠ w) :
    sumFin (fun z => (Q o z + Q w z) * Q z x) + (Q o x + Q w x) + eps4 i j k l x = 8 := by
  have h1 := A.sys.2.2.2.2.1 o x
  have h2 := A.sys.2.2.2.2.1 w x
  rw [if_neg (fun e => hxo e.symm), A.Mq_o x] at h1
  rw [if_neg (fun e => hxw e.symm), A.Mq_w x] at h2
  have e : sumFin (fun z => (Q o z + Q w z) * Q z x) =
      sumFin (fun z => Q o z * Q z x) + sumFin (fun z => Q w z * Q z x) := by
    rw [← sumFin_add]
    exact sumFin_congr (fun z => Nat.add_mul _ _ _)
  unfold eps4
  omega

/-- K5: the mate of `o` is adjacent to at most one of `o`, `w`, and never to both. -/
theorem mate_bound (A : KneserPair Q o w i j k l) (x : Fin 42) (hi : E i x = 1)
    (hj : E j x = 1) (hx : x ≠ o) : 2 * Q w x + Q o x ≤ 2 := by
  have h := A.sys.2.2.2.2.1 o x
  rw [if_neg (fun e => hx e.symm), A.Mq_o x, hi, hj] at h
  have h2 : Q o w * Q w x ≤ sumFin (fun z => Q o z * Q z x) :=
    sumFin_elem_le (fun z => Q o z * Q z x) w
  rw [A.hp] at h2
  omega

/-- K6: an orbit on lines {i, k}: 2 Q w x + Q o x ≤ 3. -/
theorem cross_bound (A : KneserPair Q o w i j k l) (x : Fin 42) (hi : E i x = 1)
    (hk : E k x = 1) : 2 * Q w x + Q o x ≤ 3 := by
  have hx : x ≠ o := fun e => by
    have := A.Eko
    rw [e] at hk
    omega
  have hj : E j x = 0 := by
    have := eps_le2 i j k A.hij A.hik A.hjk x
    omega
  have h := A.sys.2.2.2.2.1 o x
  rw [if_neg (fun e => hx e.symm), A.Mq_o x, hi, hj] at h
  have h2 : Q o w * Q w x ≤ sumFin (fun z => Q o z * Q z x) :=
    sumFin_elem_le (fun z => Q o z * Q z x) w
  rw [A.hp] at h2
  omega

/-- K7 (m = 7 only): an orbit on one line of each base, here {i, k}, is not adjacent to both
    `o` and `w`.  Uses the rows of `o`, `w` and `x` only. -/
theorem no_cross_apex (A : KneserPair Q o w i j k l) (x : Fin 42) (hi : E i x = 1)
    (hk : E k x = 1) (ho : Q o x = 1) (hw : Q w x = 1) : False := by
  have hsym := A.sys.2.2.1
  have hle := A.sys.1
  have hj : E j x = 0 := by
    have := eps_le2 i j k A.hij A.hik A.hjk x
    omega
  have hl : E l x = 0 := by
    have := eps_le2 i k l A.hik A.hil A.hkl x
    omega
  have hxo : x ≠ o := fun e => by
    rw [e, A.sys.2.1 o] at ho
    exact absurd ho (by decide)
  have hxw : x ≠ w := fun e => by
    rw [e, A.sys.2.1 w] at hw
    exact absurd hw (by decide)
  have hwx : w ≠ x := fun e => hxw e.symm
  have hox : o ≠ x := fun e => hxo e.symm
  have hxo' : Q x o = 1 := by
    rw [hsym x o]
    exact ho
  have hxw' : Q x w = 1 := by
    rw [hsym x w]
    exact hw
  have hwo : Q w o = 2 := A.swap.hp
  have eps_x : eps4 i j k l x = 2 := by
    unfold eps4
    rw [hi, hj, hk, hl]
  have dTx : dT4 i j k l x = 1 := if_pos eps_x
  have dD_x : dD4 i j k l x = 0 :=
    if_neg (fun e => by rw [eps_x] at e; exact absurd e (by decide))
  have dM_x : dM4 i j k l x = 0 :=
    if_neg (fun e => by rw [eps_x] at e; exact absurd e (by decide))
  have dM_o : dM4 i j k l o = 0 :=
    if_neg (fun e => by rw [A.eps_o] at e; exact absurd e (by decide))
  have dM_w : dM4 i j k l w = 0 :=
    if_neg (fun e => by rw [A.eps_w] at e; exact absurd e (by decide))
  -- (U) at (o, x) and (w, x): the only common neighbour of o and x is w, of w and x is o
  have U1 := A.sys.2.2.2.2.1 o x
  rw [if_neg hox, A.Mq_o x, hi, hj, ho] at U1
  have U2 := A.sys.2.2.2.2.1 w x
  rw [if_neg hwx, A.Mq_w x, hk, hl, hw] at U2
  have c1 : Q o w * Q w x = 2 * 1 := by rw [A.hp, hw]
  have c2 : Q w o * Q o x = 2 * 1 := by rw [hwo, ho]
  have ox0 : ∀ z, z ≠ w → Q o z * Q z x = 0 := fun z hz =>
    tight1 (fun z => Q o z * Q z x) w 2 (by show 2 ≤ Q o w * Q w x; omega) (by omega) z hz
  have wx0 : ∀ z, z ≠ o → Q w z * Q z x = 0 := fun z hz =>
    tight1 (fun z => Q w z * Q z x) o 2 (by show 2 ≤ Q w o * Q o x; omega) (by omega) z hz
  have xz_o : ∀ z, z ≠ w → Q o z * Q x z = 0 := fun z hz => by
    have h0 := ox0 z hz
    rw [hsym z x] at h0
    exact h0
  have xz_w : ∀ z, z ≠ o → Q w z * Q x z = 0 := fun z hz => by
    have h0 := wx0 z hz
    rw [hsym z x] at h0
    exact h0
  -- the partner u of x
  obtain ⟨u, hu⟩ := exists_partner A.sys x
  have huo : u ≠ o := fun e => by
    rw [e, hxo'] at hu
    exact absurd hu (by decide)
  have huw : u ≠ w := fun e => by
    rw [e, hxw'] at hu
    exact absurd hu (by decide)
  have ou0 : Q o u = 0 := by
    have h0 := xz_o u huw
    rw [hu] at h0
    omega
  have wu0 : Q w u = 0 := by
    have h0 := xz_w u huo
    rw [hu] at h0
    omega
  have qx_le : ∀ z, z ≠ u → Q x z ≤ 1 := fun z hz => by
    have h := hle x z
    if h2 : Q x z = 2 then exact absurd (partner_unique A.sys x u z hu h2) hz
    else omega
  have dD_o : ∀ z, dD4 i j k l z = 1 → z ≠ o := fun z hz e => by
    have h0 := dD4_eps hz
    rw [e, A.eps_o] at h0
    exact absurd h0 (by decide)
  have dD_w : ∀ z, dD4 i j k l z = 1 → z ≠ w := fun z hz e => by
    have h0 := dD4_eps hz
    rw [e, A.eps_w] at h0
    exact absurd h0 (by decide)
  -- the three rows on D
  have ptD : ∀ z, dD4 i j k l z * Q o z + dD4 i j k l z * Q w z + dD4 i j k l z * Q x z ≤
      dD4 i j k l z + dD4 i j k l z * (Q o z * Q w z) +
        (if z = u then dD4 i j k l z else 0) := by
    intro z
    rcases le_one_cases _ (dD4_le_one i j k l z) with e | e
    · if hzu : z = u then
        rw [if_pos hzu, e]
        omega
      else
        rw [if_neg hzu, e]
        omega
    · have hzo := dD_o z e
      have hzw := dD_w z e
      if hzu : z = u then
        have a0 : Q o z = 0 := by
          rw [hzu]
          exact ou0
        have b0 : Q w z = 0 := by
          rw [hzu]
          exact wu0
        have c0 : Q x z = 2 := by
          rw [hzu]
          exact hu
        rw [if_pos hzu, e]
        omega
      else
        have a1 := A.q_le_one z hzw
        have b1 := A.qw_le_one z hzo
        have c1' := qx_le z hzu
        have h3 := cov3 _ _ _ a1 b1 c1' (xz_o z hzw) (xz_w z hzo)
        rw [if_neg hzu, e]
        omega
  have sD := sumFin_le ptD
  have eL : sumFin (fun z => dD4 i j k l z * Q o z + dD4 i j k l z * Q w z +
      dD4 i j k l z * Q x z) =
      sumFin (fun z => dD4 i j k l z * Q o z) + sumFin (fun z => dD4 i j k l z * Q w z) +
        sumFin (fun z => dD4 i j k l z * Q x z) :=
    sum3 (fun z => dD4 i j k l z * Q o z) (fun z => dD4 i j k l z * Q w z)
      (fun z => dD4 i j k l z * Q x z)
  have eR : sumFin (fun z => dD4 i j k l z + dD4 i j k l z * (Q o z * Q w z) +
      (if z = u then dD4 i j k l z else 0)) =
      sumFin (fun z => dD4 i j k l z) + sumFin (fun z => dD4 i j k l z * (Q o z * Q w z)) +
        sumFin (fun z => if z = u then dD4 i j k l z else 0) :=
    sum3 (fun z => dD4 i j k l z) (fun z => dD4 i j k l z * (Q o z * Q w z))
      (fun z => if z = u then dD4 i j k l z else 0)
  have hD6 : sumFin (fun z => dD4 i j k l z) = 6 :=
    D4_count i j k l A.hij A.hik A.hil A.hjk A.hjl A.hkl
  have hdu : sumFin (fun z => if z = u then dD4 i j k l z else 0) = dD4 i j k l u :=
    sumFin_eq_single u (fun z => dD4 i j k l z)
  have hdu1 := dD4_le_one i j k l u
  -- master law for the three rows
  have mo := A.master_o
  have mw := A.master w
  rw [A.eps_w] at mw
  have mx := A.master x
  rw [eps_x] at mx
  have t_ow : dT4 i j k l w * Q o w = 1 * 2 := by rw [A.dT4_w, A.hp]
  have t_ox : dT4 i j k l x * Q o x = 1 * 1 := by rw [dTx, ho]
  have t_wo : dT4 i j k l o * Q w o = 1 * 2 := by rw [A.dT4_o, hwo]
  have t_wx : dT4 i j k l x * Q w x = 1 * 1 := by rw [dTx, hw]
  have t_xo : dT4 i j k l o * Q x o = 1 * 1 := by rw [A.dT4_o, hxo']
  have t_xw : dT4 i j k l w * Q x w = 1 * 1 := by rw [A.dT4_w, hxw']
  have lo : dT4 i j k l w * Q o w + dT4 i j k l x * Q o x ≤
      sumFin (fun z => dT4 i j k l z * Q o z) :=
    two_le_sum (fun z => dT4 i j k l z * Q o z) w x hwx
  have lw : dT4 i j k l o * Q w o + dT4 i j k l x * Q w x ≤
      sumFin (fun z => dT4 i j k l z * Q w z) :=
    two_le_sum (fun z => dT4 i j k l z * Q w z) o x hox
  have lx : dT4 i j k l o * Q x o + dT4 i j k l w * Q x w ≤
      sumFin (fun z => dT4 i j k l z * Q x z) :=
    two_le_sum (fun z => dT4 i j k l z * Q x z) o w A.o_ne_w
  -- the common neighbours of o and w: x, and the rest split into D and mid
  have p1 : Q o x * Q w x = 1 * 1 := by rw [ho, hw]
  have ptP : ∀ z, dD4 i j k l z * (Q o z * Q w z) + dM4 i j k l z * (Q o z * Q w z) +
      (if z = x then 1 else 0) ≤ Q o z * Q w z := by
    intro z
    if hzx : z = x then
      rw [if_pos hzx, hzx, dD_x, dM_x]
      omega
    else
      have h1 := dDM_le i j k l z
      rw [if_neg hzx]
      rcases le_one_cases _ (dD4_le_one i j k l z) with e1 | e1 <;>
        rcases le_one_cases _ (dM4_le_one i j k l z) with e2 | e2 <;>
          rw [e1, e2] <;> omega
  have sP := sumFin_le ptP
  have eP : sumFin (fun z => dD4 i j k l z * (Q o z * Q w z) +
      dM4 i j k l z * (Q o z * Q w z) + (if z = x then 1 else 0)) =
      sumFin (fun z => dD4 i j k l z * (Q o z * Q w z)) +
        sumFin (fun z => dM4 i j k l z * (Q o z * Q w z)) +
        sumFin (fun z : Fin 42 => if z = x then 1 else 0) :=
    sum3 (fun z => dD4 i j k l z * (Q o z * Q w z)) (fun z => dM4 i j k l z * (Q o z * Q w z))
      (fun z => if z = x then 1 else 0)
  have ex1 : sumFin (fun z : Fin 42 => if z = x then 1 else 0) = 1 :=
    sumFin_eq_single x (fun _ => 1)
  have hc := A.common_two
  -- everything is tight
  have hdu' : dD4 i j k l u = 1 := by omega
  have hSTo : sumFin (fun z => dT4 i j k l z * Q o z) ≤ 2 + 1 := by omega
  have hSTw : sumFin (fun z => dT4 i j k l z * Q w z) ≤ 2 + 1 := by omega
  have hSTx : sumFin (fun z => dT4 i j k l z * Q x z) ≤ 1 + 1 := by omega
  have hSM : sumFin (fun z => dM4 i j k l z * (Q o z * Q w z)) = 0 := by omega
  have To0 : ∀ z, z ≠ w → z ≠ x → dT4 i j k l z * Q o z = 0 := fun z h1 h2 =>
    tight2 (fun z => dT4 i j k l z * Q o z) w x hwx 2 1
      (by show 2 ≤ dT4 i j k l w * Q o w; omega) (by show 1 ≤ dT4 i j k l x * Q o x; omega)
      hSTo z h1 h2
  have Tw0 : ∀ z, z ≠ o → z ≠ x → dT4 i j k l z * Q w z = 0 := fun z h1 h2 =>
    tight2 (fun z => dT4 i j k l z * Q w z) o x hox 2 1
      (by show 2 ≤ dT4 i j k l o * Q w o; omega) (by show 1 ≤ dT4 i j k l x * Q w x; omega)
      hSTw z h1 h2
  have Tx0 : ∀ z, z ≠ o → z ≠ w → dT4 i j k l z * Q x z = 0 := fun z h1 h2 =>
    tight2 (fun z => dT4 i j k l z * Q x z) o w A.o_ne_w 1 1
      (by show 1 ≤ dT4 i j k l o * Q x o; omega) (by show 1 ≤ dT4 i j k l w * Q x w; omega)
      hSTx z h1 h2
  -- line j: an orbit on line j is in T or in mid
  have midT : ∀ z, E j z = 1 → dM4 i j k l z = 0 → dT4 i j k l z = 1 := by
    intro z h1 h2
    have hM : dM4 i j k l z = if eps4 i j k l z = 1 then 1 else 0 := rfl
    have hT : dT4 i j k l z = if eps4 i j k l z = 2 then 1 else 0 := rfl
    have hE : eps4 i j k l z = E i z + E j z + E k z + E l z := rfl
    have hle2 := A.eps_le z
    if h3 : eps4 i j k l z = 1 then
      rw [if_pos h3] at hM
      omega
    else
      have h4 : eps4 i j k l z = 2 := by omega
      rw [if_pos h4] at hT
      exact hT
  have Lo : sumFin (fun z => E j z * Q o z) = 2 := A.flipL.line_own
  have Lw : sumFin (fun z => E j z * Q w z) = 4 := A.swap.line_other j A.Ejw
  have Lx : sumFin (fun z => E j z * Q x z) = 4 := by
    have h := A.sys.2.2.2.2.2 x j
    omega
  have pLo : ∀ z, E j z * Q o z = E j z * dM4 i j k l z * Q o z := fun z =>
    line_mid_pt _ _ _ (E_le1 j z) (dM4_le_one i j k l z) (fun h1 h2 => by
      have hT := midT z h1 h2
      have hzw : z ≠ w := fun e => by
        rw [e, A.Ejw] at h1
        exact absurd h1 (by decide)
      have hzx : z ≠ x := fun e => by
        rw [e, hj] at h1
        exact absurd h1 (by decide)
      have h0 := To0 z hzw hzx
      rw [hT] at h0
      omega)
  have pLw : ∀ z, E j z * Q w z =
      E j z * dM4 i j k l z * Q w z + (if z = o then 2 else 0) := by
    intro z
    if hzo : z = o then
      rw [if_pos hzo, hzo, A.hjo, dM_o]
      omega
    else
      have h5 := line_mid_pt (E j z) (dM4 i j k l z) (Q w z) (E_le1 j z)
        (dM4_le_one i j k l z) (fun h1 h2 => by
          have hT := midT z h1 h2
          have hzx : z ≠ x := fun e => by
            rw [e, hj] at h1
            exact absurd h1 (by decide)
          have h0 := Tw0 z hzo hzx
          rw [hT] at h0
          omega)
      rw [if_neg hzo]
      omega
  have pLx : ∀ z, E j z * Q x z =
      E j z * dM4 i j k l z * Q x z + (if z = o then 1 else 0) := by
    intro z
    if hzo : z = o then
      rw [if_pos hzo, hzo, A.hjo, dM_o]
      omega
    else
      have h5 := line_mid_pt (E j z) (dM4 i j k l z) (Q x z) (E_le1 j z)
        (dM4_le_one i j k l z) (fun h1 h2 => by
          have hT := midT z h1 h2
          have hzw : z ≠ w := fun e => by
            rw [e, A.Ejw] at h1
            exact absurd h1 (by decide)
          have h0 := Tx0 z hzo hzw
          rw [hT] at h0
          omega)
      rw [if_neg hzo]
      omega
  have sLo : sumFin (fun z => E j z * Q o z) =
      sumFin (fun z => E j z * dM4 i j k l z * Q o z) := sumFin_congr pLo
  have sLw : sumFin (fun z => E j z * Q w z) =
      sumFin (fun z => E j z * dM4 i j k l z * Q w z) + 2 := by
    have h1 : sumFin (fun z => E j z * Q w z) =
        sumFin (fun z => E j z * dM4 i j k l z * Q w z + (if z = o then 2 else 0)) :=
      sumFin_congr pLw
    have h2 : sumFin (fun z => E j z * dM4 i j k l z * Q w z + (if z = o then 2 else 0)) =
        sumFin (fun z => E j z * dM4 i j k l z * Q w z) +
          sumFin (fun z : Fin 42 => if z = o then 2 else 0) :=
      sumFin_add (fun z => E j z * dM4 i j k l z * Q w z) (fun z => if z = o then 2 else 0)
    have h3 : sumFin (fun z : Fin 42 => if z = o then 2 else 0) = 2 :=
      sumFin_eq_single o (fun _ => 2)
    omega
  have sLx : sumFin (fun z => E j z * Q x z) =
      sumFin (fun z => E j z * dM4 i j k l z * Q x z) + 1 := by
    have h1 : sumFin (fun z => E j z * Q x z) =
        sumFin (fun z => E j z * dM4 i j k l z * Q x z + (if z = o then 1 else 0)) :=
      sumFin_congr pLx
    have h2 : sumFin (fun z => E j z * dM4 i j k l z * Q x z + (if z = o then 1 else 0)) =
        sumFin (fun z => E j z * dM4 i j k l z * Q x z) +
          sumFin (fun z : Fin 42 => if z = o then 1 else 0) :=
      sumFin_add (fun z => E j z * dM4 i j k l z * Q x z) (fun z => if z = o then 1 else 0)
    have h3 : sumFin (fun z : Fin 42 => if z = o then 1 else 0) = 1 :=
      sumFin_eq_single o (fun _ => 1)
    omega
  -- on the six mid orbits of line j the three rows are pairwise disjoint
  have ptM : ∀ z, E j z * dM4 i j k l z * Q o z + E j z * dM4 i j k l z * Q w z +
      E j z * dM4 i j k l z * Q x z ≤ E j z * dM4 i j k l z := fun z =>
    mid3_pt _ _ _ _ _ (E_le1 j z) (dM4_le_one i j k l z) (fun _ h2 => by
      have hzo : z ≠ o := fun e => by
        rw [e, dM_o] at h2
        exact absurd h2 (by decide)
      have hzw : z ≠ w := fun e => by
        rw [e, dM_w] at h2
        exact absurd h2 (by decide)
      have hzu : z ≠ u := fun e => by
        have hd := dDM_le i j k l z
        rw [e] at hd h2
        omega
      have pm : dM4 i j k l z * (Q o z * Q w z) ≤
          sumFin (fun z => dM4 i j k l z * (Q o z * Q w z)) :=
        sumFin_elem_le (fun z => dM4 i j k l z * (Q o z * Q w z)) z
      rw [h2] at pm
      exact excl3 _ _ _ (A.q_le_one z hzw) (A.qw_le_one z hzo) (qx_le z hzu) (by omega)
        (xz_o z hzw) (xz_w z hzo))
  have sM := sumFin_le ptM
  have eM : sumFin (fun z => E j z * dM4 i j k l z * Q o z + E j z * dM4 i j k l z * Q w z +
      E j z * dM4 i j k l z * Q x z) =
      sumFin (fun z => E j z * dM4 i j k l z * Q o z) +
        sumFin (fun z => E j z * dM4 i j k l z * Q w z) +
        sumFin (fun z => E j z * dM4 i j k l z * Q x z) :=
    sum3 (fun z => E j z * dM4 i j k l z * Q o z) (fun z => E j z * dM4 i j k l z * Q w z)
      (fun z => E j z * dM4 i j k l z * Q x z)
  have hM6 : sumFin (fun z => E j z * dM4 i j k l z) = 6 :=
    midLine_count i j k l A.hij A.hik A.hil A.hjk A.hjl A.hkl
  omega

/-- K8 (m = 7 only): an apex orbit of a Kneser pair (adjacent to both `o` and `w`) lies on at
    most one of the four lines i, j, k, l. -/
theorem apex_eps_le_one (A : KneserPair Q o w i j k l) (z : Fin 42) (ho : Q o z = 1)
    (hw : Q w z = 1) : eps4 i j k l z ≤ 1 := by
  have hE : eps4 i j k l z = E i z + E j z + E k z + E l z := rfl
  have h2 := A.eps_le z
  have b1 := E_le1 i z
  have b2 := E_le1 j z
  have b3 := E_le1 k z
  have b4 := E_le1 l z
  have hzo : z ≠ o := fun e => by
    rw [e, A.sys.2.1 o] at ho
    exact absurd ho (by decide)
  have hzw : z ≠ w := fun e => by
    rw [e, A.sys.2.1 w] at hw
    exact absurd hw (by decide)
  if hi : E i z = 1 then
    if hj : E j z = 1 then
      have h3 := A.mate_bound z hi hj hzo
      omega
    else if hk : E k z = 1 then
      exact (A.no_cross_apex z hi hk ho hw).elim
    else if hl : E l z = 1 then
      exact (A.flipR.no_cross_apex z hi hl ho hw).elim
    else
      omega
  else if hj : E j z = 1 then
    if hk : E k z = 1 then
      exact (A.flipL.no_cross_apex z hj hk ho hw).elim
    else if hl : E l z = 1 then
      exact (A.flipL.flipR.no_cross_apex z hj hl ho hw).elim
    else
      omega
  else if hk : E k z = 1 then
    if hl : E l z = 1 then
      have h3 := A.swap.mate_bound z hk hl hzw
      omega
    else
      omega
  else
    omega

/-- K8 in indicator form: an apex orbit is not in T. -/
theorem apex_not_T (A : KneserPair Q o w i j k l) (z : Fin 42) (ho : Q o z = 1)
    (hw : Q w z = 1) : dT4 i j k l z = 0 :=
  if_neg (fun e => by
    have h := A.apex_eps_le_one z ho hw
    omega)

/-- If the apex `a` lies on a line of `o`, then `w` is the only common neighbour orbit of `o`
    and `a`. -/
theorem apex_common_mid (A : KneserPair Q o w i j k l) (a : Fin 42) (hoa : Q o a = 1)
    (hwa : Q w a = 1) (hM : E i a + E j a = 1) (z : Fin 42) (hz : z ≠ w) :
    Q o z * Q z a = 0 := by
  have hoa' : o ≠ a := fun e => by
    rw [← e, A.sys.2.1 o] at hoa
    exact absurd hoa (by decide)
  have U := A.sys.2.2.2.2.1 o a
  rw [if_neg hoa', A.Mq_o a] at U
  have c : Q o w * Q w a = 2 * 1 := by rw [A.hp, hwa]
  exact tight1 (fun z => Q o z * Q z a) w 2 (by show 2 ≤ Q o w * Q w a; omega) (by omega) z hz

/-- If the apex `a` lies on no line of `o`, then `o` and `a` have three common neighbour
    orbits, counted with multiplicity (`w` counts twice). -/
theorem apex_common_D (A : KneserPair Q o w i j k l) (a : Fin 42) (hoa : Q o a = 1)
    (hD : E i a + E j a = 0) : sumFin (fun z => Q o z * Q z a) = 3 := by
  have hoa' : o ≠ a := fun e => by
    rw [← e, A.sys.2.1 o] at hoa
    exact absurd hoa (by decide)
  have U := A.sys.2.2.2.2.1 o a
  rw [if_neg hoa', A.Mq_o a] at U
  omega

/-- If the partner `x` of an orbit `a` adjacent to `o` shares a line with `a`, that line is not
    the line i of `o`. -/
theorem apex_partner_line_o (A : KneserPair Q o w i j k l) (a : Fin 42) (hoa : Q o a = 1)
    (x : Fin 42) (hx : Q a x = 2) (hva : E i a = 1) (hvx : E i x = 1) : False := by
  have hsym := A.sys.2.2.1
  have hao : Q a o = 1 := by
    rw [hsym a o]
    exact hoa
  have hox : o ≠ x := fun e => by
    rw [← e, hao] at hx
    exact absurd hx (by decide)
  have h0 := K_line_free A.sys a x hx i hva hvx o hox A.hio
  omega

/-- K12: an apex orbit that is a K-orbit (its partner `x` lies on the same base) lies in D. -/
theorem apex_K_in_D (A : KneserPair Q o w i j k l) (a : Fin 42) (hoa : Q o a = 1)
    (hwa : Q w a = 1) (x : Fin 42) (hx : Q a x = 2) (hM : Mq a x = 2) :
    eps4 i j k l a = 0 := by
  have hE : eps4 i j k l a = E i a + E j a + E k a + E l a := rfl
  have b1 := E_le1 i a
  have b2 := E_le1 j a
  have b3 := E_le1 k a
  have b4 := E_le1 l a
  have hl := Mq_two_lines a x hM
  have n1 : ¬ E i a = 1 := fun e => A.apex_partner_line_o a hoa x hx e (hl i e)
  have n2 : ¬ E j a = 1 := fun e => A.flipL.apex_partner_line_o a hoa x hx e (hl j e)
  have n3 : ¬ E k a = 1 := fun e => A.swap.apex_partner_line_o a hwa x hx e (hl k e)
  have n4 : ¬ E l a = 1 := fun e => A.swap.flipL.apex_partner_line_o a hwa x hx e (hl l e)
  omega

end KneserPair

/-- A Kneser pair of a quotient system. -/
theorem kneserPair_of {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {o w : Fin 42} {i j k l : Fin 7} (hp : Q o w = 2)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hio : E i o = 1) (hjo : E j o = 1) (hkw : E k w = 1) (hlw : E l w = 1) :
    KneserPair Q o w i j k l :=
  ⟨evenSys_of h, hp, hij, hik, hil, hjk, hjl, hkl, hio, hjo, hkw, hlw⟩

/-! ## Odd part -/

/-- K9: the rows of `o` and `w` of the odd part are orthogonal. -/
theorem sign_sum {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {o w : Fin 42} {i j k l : Fin 7} (A : KneserPair Q o w i j k l) :
    sumI (fun z => S o z * S w z) = 0 := by
  have hS := Z2QuotientMate.S_at h o w
  rw [if_neg A.o_ne_w, Z2QuotientMate.partner_S_zero h o w A.hp, G_disjoint o w A.Mq_ow] at hS
  have e : sumI (fun z => S o z * S z w) = sumI (fun z => S o z * S w z) :=
    sumI_congr (fun z => by rw [Z2QuotientMate.S_symm h z w])
  omega

/-- K10: the two apex orbits `a`, `b` of a Kneser pair carry opposite sign products. -/
theorem apex_signs {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {o w : Fin 42} {i j k l : Fin 7} (A : KneserPair Q o w i j k l)
    (a b : Fin 42) (hab : a ≠ b) (hoa : Q o a = 1) (hwa : Q w a = 1) (hob : Q o b = 1)
    (hwb : Q w b = 1) : S o a * S w a + S o b * S w b = 0 := by
  have hs := sign_sum h A
  have pa : Q o a * Q w a = 1 * 1 := by rw [hoa, hwa]
  have pb : Q o b * Q w b = 1 * 1 := by rw [hob, hwb]
  have hc := A.common_two
  have hz : ∀ z, z ≠ a → z ≠ b → S o z * S w z = 0 := by
    intro z hza hzb
    have h0 : Q o z * Q w z = 0 :=
      tight2 (fun z => Q o z * Q w z) a b hab 1 1 (by show 1 ≤ Q o a * Q w a; omega)
        (by show 1 ≤ Q o b * Q w b; omega) (by omega) z hza hzb
    if h1 : Q o z = 1 then
      if h2 : Q w z = 1 then
        rw [h1, h2] at h0
        exact absurd h0 (by decide)
      else
        rw [Z2QuotientMate.S_zero_of_not_one h h2, Int.mul_zero]
    else
      rw [Z2QuotientMate.S_zero_of_not_one h h1, Int.zero_mul]
  have e : sumI (fun z => S o z * S w z) =
      sumI (fun z => (if z = a then S o a * S w a else 0) +
        (if z = b then S o b * S w b else 0)) := by
    apply sumI_congr
    intro z
    if h1 : z = a then
      rw [if_pos h1, if_neg (show ¬ z = b from fun e => hab (h1.symm.trans e)), h1,
        Int.add_zero]
    else if h2 : z = b then
      rw [if_neg h1, if_pos h2, h2, Int.zero_add]
    else
      rw [if_neg h1, if_neg h2]
      exact (hz z h1 h2).trans (Int.add_zero 0).symm
  have e2 : sumI (fun z => (if z = a then S o a * S w a else 0) +
      (if z = b then S o b * S w b else 0)) =
      sumI (fun z : Fin 42 => if z = a then S o a * S w a else 0) +
        sumI (fun z : Fin 42 => if z = b then S o b * S w b else 0) :=
    Z2QuotientSpectrum.sumI_add (fun z : Fin 42 => if z = a then S o a * S w a else 0)
      (fun z : Fin 42 => if z = b then S o b * S w b else 0)
  have e3 : sumI (fun z : Fin 42 => if z = a then S o a * S w a else 0) = S o a * S w a :=
    Z2QuotientSpectrum.sumI_single a (S o a * S w a)
  have e4 : sumI (fun z : Fin 42 => if z = b then S o b * S w b else 0) = S o b * S w b :=
    Z2QuotientSpectrum.sumI_single b (S o b * S w b)
  omega

theorem S_pm {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {x y : Fin 42} (hq : Q x y = 1) : S x y = -1 ∨ S x y = 1 := by
  rcases h.2.2.2.2.2.2.1 x y with e | e | e
  · exact Or.inl e
  · exact absurd e ((Z2QuotientMate.Q_one h x y).1 hq)
  · exact Or.inr e

/-- The odd equation at (o, a) when G o a = 0 and the only common neighbour orbits of `o` and
    `a` are `w` (with S o w = 0) and `b`. -/
theorem S_pair_of_common {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o a b w : Fin 42) (hoa : o ≠ a) (hG : G o a = 0)
    (hSw : S o w = 0) (hz : ∀ z, z ≠ w → z ≠ b → Q o z * Q z a = 0) :
    S o b * S b a + S o a = 0 := by
  have hS := Z2QuotientMate.S_at h o a
  rw [if_neg hoa, hG] at hS
  have e : sumI (fun z => S o z * S z a) =
      sumI (fun z : Fin 42 => if z = b then S o b * S b a else 0) := by
    apply sumI_congr
    intro z
    if h1 : z = b then
      rw [if_pos h1, h1]
    else
      rw [if_neg h1]
      if h2 : z = w then
        rw [h2, hSw, Int.zero_mul]
      else
        have h0 := hz z h2 h1
        if h3 : Q o z = 1 then
          if h4 : Q z a = 1 then
            rw [h3, h4] at h0
            exact absurd h0 (by decide)
          else
            rw [Z2QuotientMate.S_zero_of_not_one h h4, Int.mul_zero]
        else
          rw [Z2QuotientMate.S_zero_of_not_one h h3, Int.zero_mul]
  have e3 : sumI (fun z : Fin 42 => if z = b then S o b * S b a else 0) = S o b * S b a :=
    Z2QuotientSpectrum.sumI_single b (S o b * S b a)
  omega

/-- K11 (m = 7, uses K8): the two apex orbits of a Kneser pair are not adjacent.  When both lie
    in D the proof uses the odd part (K10 and the odd equations at (o, a) and (w, a)). -/
theorem apex_nonadj {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {o w : Fin 42} {i j k l : Fin 7} (A : KneserPair Q o w i j k l)
    (a b : Fin 42) (hab : a ≠ b) (hoa : Q o a = 1) (hwa : Q w a = 1) (hob : Q o b = 1)
    (hwb : Q w b = 1) : Q a b = 0 := by
  have hsym := A.sys.2.2.1
  have ea := A.apex_eps_le_one a hoa hwa
  have eb := A.apex_eps_le_one b hob hwb
  have hEa : eps4 i j k l a = E i a + E j a + E k a + E l a := rfl
  have hEb : eps4 i j k l b = E i b + E j b + E k b + E l b := rfl
  have nao : a ≠ o := fun e => by
    rw [e, A.sys.2.1 o] at hoa
    exact absurd hoa (by decide)
  have naw : a ≠ w := fun e => by
    rw [e, A.sys.2.1 w] at hwa
    exact absurd hwa (by decide)
  have nbo : b ≠ o := fun e => by
    rw [e, A.sys.2.1 o] at hob
    exact absurd hob (by decide)
  have nbw : b ≠ w := fun e => by
    rw [e, A.sys.2.1 w] at hwb
    exact absurd hwb (by decide)
  if h1 : E i a + E j a = 1 then
    have h0 := A.apex_common_mid a hoa hwa h1 b nbw
    rw [hob, hsym b a] at h0
    omega
  else if h2 : E k a + E l a = 1 then
    have h0 := A.swap.apex_common_mid a hwa hoa h2 b nbo
    rw [hwb, hsym b a] at h0
    omega
  else if h3 : E i b + E j b = 1 then
    have h0 := A.apex_common_mid b hob hwb h3 a naw
    rw [hoa] at h0
    omega
  else if h4 : E k b + E l b = 1 then
    have h0 := A.swap.apex_common_mid b hwb hob h4 a nao
    rw [hwa] at h0
    omega
  else
    have ha1 : E i a + E j a = 0 := by omega
    have ha2 : E k a + E l a = 0 := by omega
    have nwb : w ≠ b := fun e => nbw e.symm
    have nob : o ≠ b := fun e => nbo e.symm
    have s3 := A.apex_common_D a hoa ha1
    have s3' := A.swap.apex_common_D a hwa ha2
    have cw : Q o w * Q w a = 2 * 1 := by rw [A.hp, hwa]
    have cb : Q o b * Q b a = 1 * Q a b := by rw [hob, hsym b a]
    have cw' : Q w o * Q o a = 2 * 1 := by rw [A.swap.hp, hoa]
    have cb' : Q w b * Q b a = 1 * Q a b := by rw [hwb, hsym b a]
    have t1 : Q o w * Q w a + Q o b * Q b a ≤ sumFin (fun z => Q o z * Q z a) :=
      two_le_sum (fun z => Q o z * Q z a) w b nwb
    if hq : Q a b = 1 then
      exfalso
      have hba : Q b a = 1 := by
        rw [hsym b a]
        exact hq
      have z0 : ∀ z, z ≠ w → z ≠ b → Q o z * Q z a = 0 := fun z h5 h6 =>
        tight2 (fun z => Q o z * Q z a) w b nwb 2 1 (by show 2 ≤ Q o w * Q w a; omega)
          (by show 1 ≤ Q o b * Q b a; omega) (by omega) z h5 h6
      have z0' : ∀ z, z ≠ o → z ≠ b → Q w z * Q z a = 0 := fun z h5 h6 =>
        tight2 (fun z => Q w z * Q z a) o b nob 2 1 (by show 2 ≤ Q w o * Q o a; omega)
          (by show 1 ≤ Q w b * Q b a; omega) (by omega) z h5 h6
      have e1 := S_pair_of_common h o a b w (fun e => nao e.symm)
        (G_disjoint o a (by rw [A.Mq_o a]; exact ha1))
        (Z2QuotientMate.partner_S_zero h o w A.hp) z0
      have e2 := S_pair_of_common h w a b o (fun e => naw e.symm)
        (G_disjoint w a (by rw [A.Mq_w a]; exact ha2))
        (Z2QuotientMate.partner_S_zero h w o A.swap.hp) z0'
      have e3 := apex_signs h A a b hab hoa hwa hob hwb
      rcases S_pm h hoa with x1 | x1 <;> rcases S_pm h hwa with x2 | x2 <;>
        rcases S_pm h hob with x3 | x3 <;> rcases S_pm h hwb with x4 | x4 <;>
          rcases S_pm h hba with x5 | x5 <;>
            (rw [x3, x5, x1] at e1; rw [x4, x5, x2] at e2; rw [x1, x2, x3, x4] at e3; omega)
    else
      omega

/-- K13a (m = 7 tables): an apex `a` on the line i of `o` (and not on j) has
    S o a = -(g i o * g i a): the vertex of `a` adjacent to rep `o` carries the twin point. -/
theorem apex_mid_sign {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {o w : Fin 42} {i j k l : Fin 7} (A : KneserPair Q o w i j k l)
    (a : Fin 42) (hoa : Q o a = 1) (hwa : Q w a = 1) (hi : E i a = 1) (hj : E j a = 0) :
    S o a = -(g i o * g i a) := by
  have hoa' : o ≠ a := fun e => by
    rw [← e, A.sys.2.1 o] at hoa
    exact absurd hoa (by decide)
  have hS := Z2QuotientMate.S_at h o a
  rw [if_neg hoa'] at hS
  have hM : Mq o a = 1 := by
    have h1 := A.Mq_o a
    omega
  have hG := G_one_line o a hM i A.hio hi
  have e : sumI (fun z => S o z * S z a) = sumI (fun _ : Fin 42 => (0 : Int)) := by
    apply sumI_congr
    intro z
    if h2 : z = w then
      rw [h2, Z2QuotientMate.partner_S_zero h o w A.hp, Int.zero_mul]
    else
      have h0 := A.apex_common_mid a hoa hwa (by omega) z h2
      if h3 : Q o z = 1 then
        if h4 : Q z a = 1 then
          rw [h3, h4] at h0
          exact absurd h0 (by decide)
        else
          rw [Z2QuotientMate.S_zero_of_not_one h h4, Int.mul_zero]
      else
        rw [Z2QuotientMate.S_zero_of_not_one h h3, Int.zero_mul]
  have e0 : sumI (fun _ : Fin 42 => (0 : Int)) = 0 := Z2QuotientSpectrum.sumI_zero
  omega

/-- K13b (m = 7): two distinct apex orbits do not both lie on the line i of `o`. -/
theorem one_apex_per_line {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {o w : Fin 42} {i j k l : Fin 7} (A : KneserPair Q o w i j k l)
    (a b : Fin 42) (hab : a ≠ b) (hoa : Q o a = 1) (hwa : Q w a = 1) (hob : Q o b = 1)
    (hwb : Q w b = 1) (hia : E i a = 1) (hib : E i b = 1) : False := by
  have ea := A.apex_eps_le_one a hoa hwa
  have eb := A.apex_eps_le_one b hob hwb
  have hEa : eps4 i j k l a = E i a + E j a + E k a + E l a := rfl
  have hEb : eps4 i j k l b = E i b + E j b + E k b + E l b := rfl
  have hja : E j a = 0 := by omega
  have hjb : E j b = 0 := by omega
  have sa := apex_mid_sign h A a hoa hwa hia hja
  have sb := apex_mid_sign h A b hob hwb hib hjb
  have hSo := h.2.2.2.2.2.2.2.2.2.1 o i
  have Lo := A.line_own
  have ca : E i a * Q o a = 1 * 1 := by rw [hia, hoa]
  have cb : E i b * Q o b = 1 * 1 := by rw [hib, hob]
  have z0 : ∀ z, z ≠ a → z ≠ b → E i z * Q o z = 0 := fun z h1 h2 =>
    tight2 (fun z => E i z * Q o z) a b hab 1 1 (by show 1 ≤ E i a * Q o a; omega)
      (by show 1 ≤ E i b * Q o b; omega) (by omega) z h1 h2
  have e : sumI (fun z => g i z * S o z) =
      sumI (fun z => (if z = a then g i a * S o a else 0) +
        (if z = b then g i b * S o b else 0)) := by
    apply sumI_congr
    intro z
    if h1 : z = a then
      rw [if_pos h1, if_neg (show ¬ z = b from fun e => hab (h1.symm.trans e)), h1,
        Int.add_zero]
    else if h2 : z = b then
      rw [if_neg h1, if_pos h2, h2, Int.zero_add]
    else
      rw [if_neg h1, if_neg h2]
      if h3 : E i z = 1 then
        have h0 := z0 z h1 h2
        rw [h3] at h0
        have hq : ¬ Q o z = 1 := by omega
        exact (show g i z * S o z = 0 by
          rw [Z2QuotientMate.S_zero_of_not_one h hq, Int.mul_zero]).trans (Int.add_zero 0).symm
      else
        have h3' : E i z = 0 := by
          have := E_le1 i z
          omega
        exact (show g i z * S o z = 0 by
          rw [g_zero i z h3', Int.zero_mul]).trans (Int.add_zero 0).symm
  have e2 : sumI (fun z => (if z = a then g i a * S o a else 0) +
      (if z = b then g i b * S o b else 0)) =
      sumI (fun z : Fin 42 => if z = a then g i a * S o a else 0) +
        sumI (fun z : Fin 42 => if z = b then g i b * S o b else 0) :=
    Z2QuotientSpectrum.sumI_add (fun z : Fin 42 => if z = a then g i a * S o a else 0)
      (fun z : Fin 42 => if z = b then g i b * S o b else 0)
  have e3 : sumI (fun z : Fin 42 => if z = a then g i a * S o a else 0) = g i a * S o a :=
    Z2QuotientSpectrum.sumI_single a (g i a * S o a)
  have e4 : sumI (fun z : Fin 42 => if z = b then g i b * S o b else 0) = g i b * S o b :=
    Z2QuotientSpectrum.sumI_single b (g i b * S o b)
  have hsum : g i a * S o a + g i b * S o b = 0 := by omega
  rcases g_pm i a hia with xa | xa <;> rcases g_pm i b hib with xb | xb <;>
    rcases g_pm i o A.hio with xo | xo <;>
      (rw [xo, xa] at sa; rw [xo, xb] at sb; rw [xa, xb] at hsum; omega)

/-- K13 (m = 7): each of the four lines i, j, k, l carries at most one apex orbit. -/
theorem apex_line_unique {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {o w : Fin 42} {i j k l : Fin 7} (A : KneserPair Q o w i j k l)
    (a b : Fin 42) (hab : a ≠ b) (hoa : Q o a = 1) (hwa : Q w a = 1) (hob : Q o b = 1)
    (hwb : Q w b = 1) (v : Fin 7) (hv : v = i ∨ v = j ∨ v = k ∨ v = l) (hva : E v a = 1)
    (hvb : E v b = 1) : False := by
  rcases hv with e | e | e | e
  · rw [e] at hva hvb
    exact one_apex_per_line h A a b hab hoa hwa hob hwb hva hvb
  · rw [e] at hva hvb
    exact one_apex_per_line h A.flipL a b hab hoa hwa hob hwb hva hvb
  · rw [e] at hva hvb
    exact one_apex_per_line h A.swap a b hab hwa hoa hwb hob hva hvb
  · rw [e] at hva hvb
    exact one_apex_per_line h A.swap.flipL a b hab hwa hoa hwb hob hva hvb

/-- The all-Kneser target (PENDING; this is a definition, nothing here proves it): no quotient
    system has only Kneser partners. -/
def AllKneserImpossible : Prop :=
  ∀ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int), QuotientSystem Q S →
    (∀ o x : Fin 42, Q o x = 2 → Mq o x = 0) → False

#print axioms D4_count
#print axioms midLine_count
#print axioms G_disjoint
#print axioms eps4_le2
#print axioms n2_one_even
#print axioms exists_partner
#print axioms KneserPair.swap
#print axioms KneserPair.flipL
#print axioms KneserPair.flipR
#print axioms KneserPair.Mq_ow
#print axioms KneserPair.common_two
#print axioms KneserPair.apex_count
#print axioms KneserPair.line_own
#print axioms KneserPair.line_other
#print axioms KneserPair.master
#print axioms KneserPair.master_o
#print axioms KneserPair.star
#print axioms KneserPair.mate_bound
#print axioms KneserPair.cross_bound
#print axioms KneserPair.no_cross_apex
#print axioms KneserPair.apex_eps_le_one
#print axioms KneserPair.apex_not_T
#print axioms kneserPair_of
#print axioms sign_sum
#print axioms apex_signs
#print axioms KneserPair.apex_common_mid
#print axioms KneserPair.apex_common_D
#print axioms S_pair_of_common
#print axioms apex_nonadj
#print axioms Mq_two_lines
#print axioms K_line_free
#print axioms KneserPair.apex_partner_line_o
#print axioms KneserPair.apex_K_in_D
#print axioms g_pm
#print axioms g_zero
#print axioms G_one_line
#print axioms apex_mid_sign
#print axioms one_apex_per_line
#print axioms apex_line_unique

end Z2KneserPair
end Matrix99
