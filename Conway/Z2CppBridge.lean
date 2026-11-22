/-
  Conway/Z2CppBridge.lean

  Problem C'' (r00, K = ∅) bridge and odd-part / double-cover structural theorems for anchor
  partner pairs, extending `Conway/Z2AnchorC2.lean` and `Conway/Z2KneserPair.lean`.

  Everything is derived directly from `QuotientSystem Q S` (or its even part `EvenSys Q`);
  no hypothesis restates a conclusion, and nothing here claims `CppKEmpty`,
  `AllKneserImpossible`, or the nonexistence of `r00` (all three remain PENDING).

  Main results (all PROVED (choice-free), `#print axioms` at end of file):
  1. `no_r00_of_CppKEmpty_AllKneser`: conditional reduction of `r00` (`K = ∅`) to
     `CppKEmpty` and `AllKneserImpossible`.
  2. `AnchorPair.exists_wstar`, `AnchorPair.exists_u0`, `AnchorPair.u0_unique`,
     `AnchorPair.wstar_unique`: constructive existence and uniqueness of the doubly covered
     orbit `w* ∈ D` and uncovered orbit `u0 ∈ D`.
  3. `AnchorPair.wstar_sign`: odd-part sign law `S o ws * S w ws = -(g i o * g i w)` from `(S)`
     at `(o, w)`.
  4. `AnchorPair.wstar_o_nbr_one`, `AnchorPair.wstar_w_nbr_one`, `AnchorPair.wstar_W1`:
     `w*` has exactly one neighbour among `o`'s cover-1 neighbours and one among `w`'s, so
     `Σ_{z ≠ o, w} (Q o z + Q w z) * Q z ws = 2` (Gate 0 verified on 2,376 m=11 AnchorPairs).
  5. `AnchorPair.wstar_partner_cover_zero`: the partner `p` of `w*` satisfies
     `Q o p = 0 ∧ Q w p = 0`.
  6. `AnchorPair.wstar_W2`: exact m=7 `master + star` identity at `w*`:
     `Σ_{z ∈ T \ {o,w}} Q z ws + Σ_{z ∈ M} (Q o z + Q w z) * Q z ws = Q u0 ws`.
  7. `AnchorPair.wstar_partner_not_T` and `AnchorPair.wstar_partner_in_D_eq_u0`: at m = 7, the
     partner `p` of `w*` cannot lie in `T = {ε = 2}`, and if `p ∈ D` then `p = u0`.
  8. `AnchorPair.wstar_partner_mid_of_mate_u0`: in `r00` (`K = ∅`), if `u0` is the mate of
     `w*` (`Mq ws u0 = 2`), then the partner `p` of `w*` has `ε(p) = 1` (neither `T` nor `D`).
-/
import Conway.Z2KneserPair

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_split sumFin_le
  sumFin_elem_le)

namespace Z2CppBridge
open Z2Quotient Z2AnchorC2 Z2KneserPair

/-! ## Kernel tables -/

/-- `Mq o x ≤ 2` for all pairs of orbits. PROVED (choice-free), axioms `[propext]`. -/
theorem Mq_le_two : ∀ o x : Fin 42, Mq o x ≤ 2 := by decide +kernel

/-- Indicator of `M = {eps = 1}` (the 24 orbits meeting exactly one of lines `i, j, k`). -/
def dM (i j k : Fin 7) (z : Fin 42) : Nat := if E i z + E j z + E k z = 1 then 1 else 0

/-- Indicator of `T \ {o, w}`. -/
def dT' (i j k : Fin 7) (o w z : Fin 42) : Nat :=
  if z = o then 0 else if z = w then 0 else dT i j k z

/-! ## Conditional reduction of `r00` to `CppKEmpty` and `AllKneserImpossible` -/

/-- Conditional reduction: `CppKEmpty` and `AllKneserImpossible` together refute every
    `r00` (`K = ∅`) `QuotientSystem`.  This is an implication only; both hypotheses remain PENDING.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem no_r00_of_CppKEmpty_AllKneser
    (hC : CppKEmpty) (hK : AllKneserImpossible)
    (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (h : QuotientSystem Q S) (hK0 : ∀ a b : Fin 42, Mq a b = 2 → Q a b ≠ 2) : False := by
  apply hK Q S h
  intro o x hq
  have hle := Mq_le_two o x
  have hne2 : Mq o x ≠ 2 := fun h2 => hK0 o x h2 hq
  have hne1 : Mq o x ≠ 1 := hC Q S h hK0 o x hq
  omega

/-! ## Constructive existence of `w*` and `u0` in `D` -/

theorem exists_of_sumFin_pos (f : Fin 42 → Nat) (h : 0 < sumFin f) : ∃ z : Fin 42, 0 < f z := by
  cases e : (List.finRange 42).find? (fun z => decide (0 < f z)) with
  | none =>
    exfalso
    have hall := List.find?_eq_none.mp e
    have hz : sumFin f = 0 := by
      have h0 : sumFin f = sumFin (fun _ : Fin 42 => 0) := by
        apply sumFin_congr
        intro z
        have hn : ¬ 0 < f z := fun hpos =>
          hall z (List.mem_finRange z) (decide_eq_true hpos)
        omega
      rw [h0]
      decide
    omega
  | some z =>
    exact ⟨z, of_decide_eq_true (List.find?_some (p := fun u => decide (0 < f u)) e)⟩

namespace AnchorPair
variable {Q : Fin 42 → Fin 42 → Nat} {o w : Fin 42} {i j k : Fin 7}

/-- Constructive existence of the doubly covered orbit `w* ∈ D`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem exists_wstar (A : AnchorPair Q o w i j k) :
    ∃ ws : Fin 42, dD i j k ws = 1 ∧ Q o ws = 1 ∧ Q w ws = 1 := by
  have hd := A.double_cover
  obtain ⟨ws, hpos⟩ := exists_of_sumFin_pos (fun z => dD i j k z * (Q o z * Q w z)) (by omega)
  have hdle := dD_le_one i j k ws
  have hD : dD i j k ws = 1 := by
    if h0 : dD i j k ws = 0 then
      rw [h0, Nat.zero_mul] at hpos; omega
    else omega
  have hzw := A.ne_w_of_D hD
  have hzo := A.ne_o_of_D hD
  have l1 := A.q_le_one ws hzw
  have l2 := A.swap.q_le_one ws hzo
  rw [hD, Nat.one_mul] at hpos
  have ho1 : Q o ws = 1 := by
    if h0 : Q o ws = 0 then rw [h0, Nat.zero_mul] at hpos; omega else omega
  have hw1 : Q w ws = 1 := by
    if h0 : Q w ws = 0 then rw [h0, Nat.mul_zero] at hpos; omega else omega
  exact ⟨ws, hD, ho1, hw1⟩

/-- Constructive existence of the uncovered orbit `u0 ∈ D`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem exists_u0 (A : AnchorPair Q o w i j k) :
    ∃ u0 : Fin 42, dD i j k u0 = 1 ∧ Q o u0 = 0 ∧ Q w u0 = 0 := by
  have hu := A.uncovered_count
  obtain ⟨u0, hpos⟩ := exists_of_sumFin_pos
    (fun z => if dD i j k z = 1 then (if Q o z + Q w z = 0 then 1 else 0) else 0) (by omega)
  if hD : dD i j k u0 = 1 then
    rw [if_pos hD] at hpos
    if h0 : Q o u0 + Q w u0 = 0 then
      exact ⟨u0, hD, by omega, by omega⟩
    else
      rw [if_neg h0] at hpos; omega
  else
    rw [if_neg hD] at hpos; omega

/-- Uniqueness of the uncovered orbit `u0 ∈ D`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem u0_unique (A : AnchorPair Q o w i j k) {u0 z : Fin 42}
    (huD : dD i j k u0 = 1) (huo : Q o u0 = 0) (huw : Q w u0 = 0)
    (hzD : dD i j k z = 1) (hzo : Q o z = 0) (hzw : Q w z = 0) : z = u0 := by
  let f : Fin 42 → Nat :=
    fun x => if dD i j k x = 1 then (if Q o x + Q w x = 0 then 1 else 0) else 0
  have hsf : sumFin f = 1 := A.uncovered_count
  have hfu : f u0 = 1 := by
    show (if dD i j k u0 = 1 then (if Q o u0 + Q w u0 = 0 then 1 else 0) else 0) = 1
    rw [if_pos huD, if_pos (by omega)]
  have hfz : f z = 1 := by
    show (if dD i j k z = 1 then (if Q o z + Q w z = 0 then 1 else 0) else 0) = 1
    rw [if_pos hzD, if_pos (by omega)]
  if hne : z = u0 then exact hne
  else
    exfalso
    have h0 := tight1 f u0 1 (by omega) (by omega) z hne
    omega

/-- Uniqueness of the doubly covered orbit `w*`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem wstar_unique (A : AnchorPair Q o w i j k) {ws z : Fin 42}
    (h1 : Q o ws = 1) (h2 : Q w ws = 1) (hz1 : Q o z = 1) (hz2 : Q w z = 1) : z = ws := by
  have hc := A.common_one
  if hne : z = ws then exact hne
  else
    exfalso
    have h0 := tight1 (fun x => Q o x * Q w x) ws 1 (by rw [h1, h2]; decide) (by omega) z hne
    rw [hz1, hz2] at h0
    exact absurd h0 (by decide)

/-! ## Odd-part sign law at `w*` -/

/-- Odd-part sign law: `S o ws * S w ws = -(g i o * g i w)` from `(S)` at `(o, w)`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem wstar_sign {S : Fin 42 → Fin 42 → Int} (h : QuotientSystem Q S)
    (A : AnchorPair Q o w i j k) {ws : Fin 42} (ho1 : Q o ws = 1) (hw1 : Q w ws = 1) :
    S o ws * S w ws = -(g i o * g i w) := by
  have hS := Z2QuotientMate.S_at h o w
  have hM : Mq o w = 1 := by
    rw [A.Mq_o w, A.hiw, A.Ejw]
  have hG := G_one_line o w hM i A.hio A.hiw
  rw [if_neg A.o_ne_w, Z2QuotientMate.partner_S_zero h o w A.hp, hG] at hS
  have hc := A.common_one
  have hz : ∀ z, z ≠ ws → S o z * S z w = 0 := by
    intro z hne
    have h0 := tight1 (fun x => Q o x * Q w x) ws 1 (by rw [ho1, hw1]; decide) (by omega) z hne
    if h1 : Q o z = 1 then
      if h2 : Q w z = 1 then
        rw [h1, h2] at h0
        exact absurd h0 (by decide)
      else
        have h2' : ¬ Q z w = 1 := by rw [A.sys.2.2.1 z w]; exact h2
        rw [Z2QuotientMate.S_zero_of_not_one h h2', Int.mul_zero]
    else
      rw [Z2QuotientMate.S_zero_of_not_one h h1, Int.zero_mul]
  have e1 : sumI (fun z => S o z * S z w) =
      sumI (fun z : Fin 42 => if z = ws then S o ws * S ws w else 0) := by
    apply sumI_congr
    intro z
    if h1 : z = ws then rw [if_pos h1, h1]
    else rw [if_neg h1]; exact hz z h1
  have e2 : sumI (fun z : Fin 42 => if z = ws then S o ws * S ws w else 0) = S o ws * S ws w :=
    Z2QuotientSpectrum.sumI_single ws (S o ws * S ws w)
  have e3 : S ws w = S w ws := Z2QuotientMate.S_symm h ws w
  rw [e1, e2, e3] at hS
  omega

/-! ## Identities (W1) and (W2) at `w*`, and partner exclusions -/

theorem Mq_o_of_D (A : AnchorPair Q o w i j k) {z : Fin 42} (hD : dD i j k z = 1) :
    Mq o z = 0 := by
  have he := dD_eps hD
  rw [A.Mq_o z]
  omega

/-- `w*` has exactly one neighbour among `o`'s neighbours other than `w`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem wstar_o_nbr_one (A : AnchorPair Q o w i j k) {ws : Fin 42}
    (hD : dD i j k ws = 1) (ho1 : Q o ws = 1) (hw1 : Q w ws = 1) :
    sumFin (fun z => if z = w then 0 else Q o z * Q z ws) = 1 := by
  have hU := A.sys.2.2.2.2.1 o ws
  have hne : o ≠ ws := fun e => A.ne_o_of_D hD e.symm
  rw [if_neg hne, ho1, Mq_o_of_D A hD] at hU
  have es : sumFin (fun z => Q o z * Q z ws) =
      sumFin (fun z => (if z = w then 0 else Q o z * Q z ws) +
        (if z = w then Q o w * Q w ws else 0)) := by
    apply sumFin_congr
    intro z
    if hz : z = w then rw [if_pos hz, if_pos hz, hz]; omega
    else rw [if_neg hz, if_neg hz]; omega
  rw [es, sumFin_add, sumFin_eq_single w (fun _ => Q o w * Q w ws), A.hp, hw1] at hU
  omega

/-- `w*` has exactly one neighbour among `w`'s neighbours other than `o`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem wstar_w_nbr_one (A : AnchorPair Q o w i j k) {ws : Fin 42}
    (hD : dD i j k ws = 1) (ho1 : Q o ws = 1) (hw1 : Q w ws = 1) :
    sumFin (fun z => if z = o then 0 else Q w z * Q z ws) = 1 := by
  have hD' : dD i k j ws = 1 := by rw [dD_comm]; exact hD
  exact wstar_o_nbr_one A.swap hD' hw1 ho1

/-- Identity (W1): `Σ_{z ≠ o, w} (Q o z + Q w z) * Q z ws = 2`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem wstar_W1 (A : AnchorPair Q o w i j k) {ws : Fin 42}
    (hD : dD i j k ws = 1) (ho1 : Q o ws = 1) (hw1 : Q w ws = 1) :
    sumFin (fun z => if z = o then 0 else if z = w then 0 else (Q o z + Q w z) * Q z ws) = 2 := by
  have h1 := wstar_o_nbr_one A hD ho1 hw1
  have h2 := wstar_w_nbr_one A hD ho1 hw1
  have hadd : sumFin (fun z => if z = o then 0 else if z = w then 0 else (Q o z + Q w z) * Q z ws) =
      sumFin (fun z => if z = w then 0 else Q o z * Q z ws) +
        sumFin (fun z => if z = o then 0 else Q w z * Q z ws) := by
    rw [← sumFin_add]
    apply sumFin_congr
    intro z
    if hzo : z = o then
      rw [if_pos hzo, if_neg (fun e => A.o_ne_w (hzo.symm.trans e)), if_pos hzo, hzo,
        A.sys.2.1 o, Nat.zero_mul]
    else if hzw : z = w then
      rw [if_neg hzo, if_pos hzw, if_pos hzw, if_neg hzo, hzw, A.sys.2.1 w, Nat.zero_mul]
    else
      rw [if_neg hzo, if_neg hzw, if_neg hzw, if_neg hzo, Nat.add_mul]
  omega

/-- The partner `p` of `w*` has `Q o p = 0 ∧ Q w p = 0` (cover 0).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem wstar_partner_cover_zero (A : AnchorPair Q o w i j k) {ws p : Fin 42}
    (hD : dD i j k ws = 1) (ho1 : Q o ws = 1) (hw1 : Q w ws = 1) (hp : Q ws p = 2) :
    Q o p = 0 ∧ Q w p = 0 := by
  have hsym := A.sys.2.2.1
  have hpo : p ≠ o := fun e => by
    have : Q o ws = 2 := by rw [← e, hsym p ws]; exact hp
    omega
  have hpw : p ≠ w := fun e => by
    have : Q w ws = 2 := by rw [← e, hsym p ws]; exact hp
    omega
  have h1 := wstar_o_nbr_one A hD ho1 hw1
  have h2 := wstar_w_nbr_one A hD ho1 hw1
  have l1 : (if p = w then 0 else Q o p * Q p ws) ≤
      sumFin (fun z => if z = w then 0 else Q o z * Q z ws) :=
    sumFin_elem_le (fun z => if z = w then 0 else Q o z * Q z ws) p
  have l2 : (if p = o then 0 else Q w p * Q p ws) ≤
      sumFin (fun z => if z = o then 0 else Q w z * Q z ws) :=
    sumFin_elem_le (fun z => if z = o then 0 else Q w z * Q z ws) p
  rw [if_neg hpw, hsym p ws, hp] at l1
  rw [if_neg hpo, hsym p ws, hp] at l2
  exact ⟨by omega, by omega⟩

/-- Pointwise decomposition of the `D`-part of `(W1)` into `D`-sum minus `Q u0 ws`. -/
theorem wstar_D_cover_eq (A : AnchorPair Q o w i j k) {ws u0 : Fin 42}
    (hD : dD i j k ws = 1) (ho1 : Q o ws = 1) (hw1 : Q w ws = 1)
    (huD : dD i j k u0 = 1) (huo : Q o u0 = 0) (huw : Q w u0 = 0) (z : Fin 42) :
    dD i j k z * ((Q o z + Q w z) * Q z ws) + (if z = u0 then Q u0 ws else 0) =
      dD i j k z * Q z ws := by
  if hDz : dD i j k z = 1 then
    if hzu : z = u0 then
      rw [hzu, huD, huo, huw, if_pos rfl]
      omega
    else if hzw : z = ws then
      rw [if_neg hzu, hzw, hD, A.sys.2.1 ws]
      omega
    else
      rw [hDz, if_neg hzu]
      have l1 := A.q_le_one z (A.ne_w_of_D hDz)
      have l2 := A.swap.q_le_one z (A.ne_o_of_D hDz)
      have hne0 : Q o z + Q w z ≠ 0 := fun e =>
        hzu (u0_unique A huD huo huw hDz (by omega) (by omega))
      have hcov1 : Q o z + Q w z = 1 := by
        if h1 : Q o z = 1 then
          if h2 : Q w z = 1 then exact absurd (wstar_unique A ho1 hw1 h1 h2) hzw
          else omega
        else omega
      rw [hcov1]
      omega
  else
    have hD0 : dD i j k z = 0 := by have := dD_le_one i j k z; omega
    have hzu : z ≠ u0 := fun e => by rw [e, huD] at hD0; exact absurd hD0 (by decide)
    rw [hD0, if_neg hzu]
    omega

/-- Pointwise partition of `(W1)` summand into `D` and `M` (`T \ {o,w}` has cover 0 by `T_zero`). -/
theorem wstar_W1_split_pt (A : AnchorPair Q o w i j k) {ws : Fin 42} (z : Fin 42) :
    (if z = o then 0 else if z = w then 0 else (Q o z + Q w z) * Q z ws) =
      dD i j k z * ((Q o z + Q w z) * Q z ws) + dM i j k z * ((Q o z + Q w z) * Q z ws) := by
  have he := eps_le2 i j k A.hij A.hik A.hjk z
  if hzo : z = o then
    have he2 : E i z + E j z + E k z = 2 := by
      rw [hzo]; have := A.hio; have := A.hjo; have := A.Eko; omega
    have hD0 : dD i j k z = 0 := if_neg (by omega)
    have hM0 : dM i j k z = 0 := if_neg (by omega)
    rw [if_pos hzo, hD0, hM0]; omega
  else if hzw : z = w then
    have he2 : E i z + E j z + E k z = 2 := by
      rw [hzw]; have := A.hiw; have := A.hkw; have := A.Ejw; omega
    have hD0 : dD i j k z = 0 := if_neg (by omega)
    have hM0 : dM i j k z = 0 := if_neg (by omega)
    rw [if_neg hzo, if_pos hzw, hD0, hM0]; omega
  else
    rw [if_neg hzo, if_neg hzw]
    have h3 : E i z + E j z + E k z = 0 ∨ E i z + E j z + E k z = 1 ∨
        E i z + E j z + E k z = 2 := by omega
    rcases h3 with e0 | e1 | e2
    · have hD1 : dD i j k z = 1 := if_pos e0
      have hM0 : dM i j k z = 0 := if_neg (by omega)
      rw [hD1, hM0]; omega
    · have hD0 : dD i j k z = 0 := if_neg (by omega)
      have hM1 : dM i j k z = 1 := if_pos e1
      rw [hD0, hM1]; omega
    · have hD0 : dD i j k z = 0 := if_neg (by omega)
      have hM0 : dM i j k z = 0 := if_neg (by omega)
      have hqo : Q o z = 0 := A.T_zero z e2 hzw
      have hqw : Q w z = 0 := A.swap.T_zero z (by omega) hzo
      rw [hD0, hM0, hqo, hqw]; omega

/-- Identity (W2) (m = 7): `Σ_{T \ {o,w}} Q z ws + Σ_{M} (Q o z + Q w z) Q z ws = Q u0 ws`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem wstar_W2 (A : AnchorPair Q o w i j k) {ws u0 : Fin 42}
    (hD : dD i j k ws = 1) (ho1 : Q o ws = 1) (hw1 : Q w ws = 1)
    (huD : dD i j k u0 = 1) (huo : Q o u0 = 0) (huw : Q w u0 = 0) :
    sumFin (fun z => dT' i j k o w z * Q z ws) +
      sumFin (fun z => dM i j k z * ((Q o z + Q w z) * Q z ws)) = Q u0 ws := by
  have hsym := A.sys.2.2.1
  have hW1 := wstar_W1 A hD ho1 hw1
  have hsp : sumFin (fun z => if z = o then 0 else if z = w then 0 else (Q o z + Q w z) * Q z ws) =
      sumFin (fun z => dD i j k z * ((Q o z + Q w z) * Q z ws)) +
        sumFin (fun z => dM i j k z * ((Q o z + Q w z) * Q z ws)) := by
    rw [← sumFin_add]
    exact sumFin_congr (wstar_W1_split_pt A (ws := ws))
  have hDrel : sumFin (fun z => dD i j k z * ((Q o z + Q w z) * Q z ws)) + Q u0 ws =
      sumFin (fun z => dD i j k z * Q z ws) := by
    have hsu : sumFin (fun z : Fin 42 => if z = u0 then Q u0 ws else 0) = Q u0 ws :=
      sumFin_eq_single u0 (fun _ => Q u0 ws)
    rw [← hsu, ← sumFin_add]
    exact sumFin_congr (wstar_D_cover_eq A hD ho1 hw1 huD huo huw)
  have hm := A.master ws
  have hews := dD_eps hD
  have eDsym : sumFin (fun z => dD i j k z * Q ws z) = sumFin (fun z => dD i j k z * Q z ws) :=
    sumFin_congr (fun z => by rw [hsym ws z])
  have eTsym : sumFin (fun z => dT i j k z * Q ws z) = sumFin (fun z => dT i j k z * Q z ws) :=
    sumFin_congr (fun z => by rw [hsym ws z])
  have hTo : dT i j k o = 1 := if_pos (by have := A.hio; have := A.hjo; have := A.Eko; omega)
  have hTw : dT i j k w = 1 := A.dT_w
  have eTsplit : sumFin (fun z => dT i j k z * Q z ws) =
      sumFin (fun z => dT' i j k o w z * Q z ws) + 2 := by
    have s1 : sumFin (fun z : Fin 42 => if z = o then 1 else 0) = 1 :=
      sumFin_eq_single o (fun _ => 1)
    have s2 : sumFin (fun z : Fin 42 => if z = w then 1 else 0) = 1 :=
      sumFin_eq_single w (fun _ => 1)
    have hadd : sumFin (fun z => dT' i j k o w z * Q z ws) +
        (sumFin (fun z : Fin 42 => if z = o then 1 else 0) +
         sumFin (fun z : Fin 42 => if z = w then 1 else 0)) =
        sumFin (fun z => dT i j k z * Q z ws) := by
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_congr
      intro z
      unfold dT'
      if hzo : z = o then
        rw [if_pos hzo, if_pos hzo, if_neg (fun e => A.o_ne_w (hzo.symm.trans e)), hzo, hTo, ho1]
      else if hzw : z = w then
        rw [if_neg hzo, if_pos hzw, if_neg hzo, if_pos hzw, hzw, hTw, hw1]
      else
        rw [if_neg hzo, if_neg hzw, if_neg hzo, if_neg hzw]
        omega
    omega
  omega

/-- At m = 7, the partner `p` of `w*` cannot lie in `T = {ε = 2}` (so `p ∉ {o, w, ō, w̄, G0, G1}`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem wstar_partner_not_T (A : AnchorPair Q o w i j k) {ws p : Fin 42}
    (hD : dD i j k ws = 1) (ho1 : Q o ws = 1) (hw1 : Q w ws = 1) (hp : Q ws p = 2) :
    E i p + E j p + E k p ≠ 2 := by
  intro hT
  obtain ⟨u0, huD, huo, huw⟩ := exists_u0 A
  have hW2 := wstar_W2 A hD ho1 hw1 huD huo huw
  have hsym := A.sys.2.2.1
  have hpo : p ≠ o := fun e => by
    have : Q o ws = 2 := by rw [← e, hsym p ws]; exact hp
    omega
  have hpw : p ≠ w := fun e => by
    have : Q w ws = 2 := by rw [← e, hsym p ws]; exact hp
    omega
  have hdTp : dT' i j k o w p = 1 := by
    unfold dT' dT
    rw [if_neg hpo, if_neg hpw, if_pos hT]
  have hle : dT' i j k o w p * Q p ws ≤ sumFin (fun z => dT' i j k o w z * Q z ws) :=
    sumFin_elem_le (fun z => dT' i j k o w z * Q z ws) p
  rw [hdTp, hsym p ws, hp] at hle
  have hq2 : Q u0 ws = 2 := by
    have := A.sys.1 u0 ws
    omega
  have heq : u0 = p := partner_unique A.sys ws p u0 hp (by rw [hsym ws u0]; exact hq2)
  have he0 := dD_eps huD
  rw [heq] at he0
  omega

/-- At m = 7, if the partner `p` of `w*` lies in `D`, then `p = u0`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem wstar_partner_in_D_eq_u0 (A : AnchorPair Q o w i j k) {ws u0 p : Fin 42}
    (hD : dD i j k ws = 1) (ho1 : Q o ws = 1) (hw1 : Q w ws = 1)
    (huD : dD i j k u0 = 1) (huo : Q o u0 = 0) (huw : Q w u0 = 0)
    (hp : Q ws p = 2) (hpD : dD i j k p = 1) : p = u0 := by
  obtain ⟨hpo, hpw⟩ := wstar_partner_cover_zero A hD ho1 hw1 hp
  exact u0_unique A huD huo huw hpD hpo hpw

/-- In `r00` (`K = ∅`), if `u0` is the mate of `w*` (`Mq ws u0 = 2`), then the partner `p` of
    `w*` lies in neither `T` nor `D` (it must have `ε(p) = 1`, with cover 0).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem wstar_partner_mid_of_mate_u0 (A : AnchorPair Q o w i j k)
    (hK0 : ∀ a b : Fin 42, Mq a b = 2 → Q a b ≠ 2) {ws u0 p : Fin 42}
    (hD : dD i j k ws = 1) (ho1 : Q o ws = 1) (hw1 : Q w ws = 1)
    (huD : dD i j k u0 = 1) (huo : Q o u0 = 0) (huw : Q w u0 = 0)
    (hmate : Mq ws u0 = 2) (hp : Q ws p = 2) : E i p + E j p + E k p = 1 := by
  have hle := eps_le2 i j k A.hij A.hik A.hjk p
  have hne2 := wstar_partner_not_T A hD ho1 hw1 hp
  if h0 : E i p + E j p + E k p = 0 then
    exfalso
    have hpD : dD i j k p = 1 := dD_of_eps h0
    have heq := wstar_partner_in_D_eq_u0 A hD ho1 hw1 huD huo huw hp hpD
    rw [heq] at hp
    exact hK0 ws u0 hmate hp
  else omega

end AnchorPair

#print axioms Mq_le_two
#print axioms no_r00_of_CppKEmpty_AllKneser
#print axioms AnchorPair.exists_wstar
#print axioms AnchorPair.exists_u0
#print axioms AnchorPair.u0_unique
#print axioms AnchorPair.wstar_unique
#print axioms AnchorPair.wstar_sign
#print axioms AnchorPair.wstar_o_nbr_one
#print axioms AnchorPair.wstar_w_nbr_one
#print axioms AnchorPair.wstar_W1
#print axioms AnchorPair.wstar_partner_cover_zero
#print axioms AnchorPair.wstar_W2
#print axioms AnchorPair.wstar_partner_not_T
#print axioms AnchorPair.wstar_partner_in_D_eq_u0
#print axioms AnchorPair.wstar_partner_mid_of_mate_u0

end Z2CppBridge
end Matrix99
