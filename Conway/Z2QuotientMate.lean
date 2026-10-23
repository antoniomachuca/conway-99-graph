/-
  Conway/Z2QuotientMate.lean

  What a `QuotientSystem` forces about the mate orbit, from the quotient equations
  alone.  The mod-7 rank bound in `Conway/Z2QuotientMod7.lean` is not used.

  Every row has a unique partner: one entry 2 and ten entries 1 (`partner`,
  `ones_ten`).  `Q o (mate o) = 2` if and only if that partner is the mate.
  `(Ue)` on each edge `v ∈ e(o)` is the identity
    `Q o (mate o) + (mass on the other orbits through v) = 2`
  (`edge_defect`).  A type-1 partner, `Mq = 1`, forces the mate entry to be 0.
  A type-0 partner, `Mq = 0`, leaves it in `{0, 1}`.  Both satisfy `edge_defect`.
  The partner column of `S` is 0, and `G o (mate o) = 0`, so equation `(S)` at
  the mate pair is the same signed overlap for a mate entry 0 and a mate entry 2.

  No non-mate partner is excluded.  The count that excludes them in
  `Z2NoTwin.no_twin` is the equality of complementary edge-pair contributions
  (`G_pair`).  Its proof uses `closure`, `sB_one` and `sB_meet`, and those use
  `Q o (mate o) = 2` at every orbit.  `(U)` at a single meeting pair only gives
  the odd common-neighbour count 3 when that pair entry happens to be 0
  (  `meet_common_zero`).  hZ2 stays PENDING.

  Status: PROVED (choice-free).  Every `#print axioms` line is a subset of
  [propext, Quot.sound].  Exit code 0 for
  `lake env lean -M2048 -j1 Conway/Z2QuotientMate.lean`.
-/
import Conway.Z2TwinQuotient

namespace Matrix99
namespace Z2QuotientMate
open ConwayOrbit
open Z2Quotient Z2TwinQuotient
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_le)

variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

/-! ## The equations -/

theorem Q_le (h : QuotientSystem Q S) (o o' : Fin 42) : Q o o' ≤ 2 := h.1 o o'

theorem Q_diag (h : QuotientSystem Q S) (o : Fin 42) : Q o o = 0 := h.2.1 o

theorem Q_symm (h : QuotientSystem Q S) (o o' : Fin 42) : Q o o' = Q o' o := h.2.2.1 o o'

theorem Q_row (h : QuotientSystem Q S) (o : Fin 42) : sumFin (Q o) = 12 := h.2.2.2.1 o

theorem U_at (h : QuotientSystem Q S) (o o' : Fin 42) :
    sumFin (fun w => Q o w * Q w o') + Q o o' + Mq o o' =
      (if o = o' then 12 else 0) + 4 :=
  h.2.2.2.2.1 o o'

theorem Ue_at (h : QuotientSystem Q S) (o : Fin 42) (v : Fin 7) :
    sumFin (fun w => E v w * Q o w) + 2 * E v o = 4 :=
  h.2.2.2.2.2.1 o v

theorem S_symm (h : QuotientSystem Q S) (o o' : Fin 42) : S o o' = S o' o :=
  h.2.2.2.2.2.2.2.1 o o'

theorem S_at (h : QuotientSystem Q S) (o o' : Fin 42) :
    sumI (fun w => S o w * S w o') + S o o' = (if o = o' then 12 else 0) - G o o' :=
  h.2.2.2.2.2.2.2.2.1 o o'

theorem Q_one (h : QuotientSystem Q S) (o o' : Fin 42) : Q o o' = 1 ↔ S o o' ≠ 0 :=
  h.2.2.2.2.2.2.2.2.2.2 o o'

/-! ## One partner, ten ordinary neighbours -/

theorem sq_row (h : QuotientSystem Q S) (o : Fin 42) :
    sumFin (fun w => Q o w * Q o w) = 14 := by
  have hU := U_at h o o
  have hsym : sumFin (fun w => Q o w * Q w o) = sumFin (fun w => Q o w * Q o w) :=
    sumFin_congr (fun w => by rw [Q_symm h w o])
  rw [if_pos rfl, Q_diag h o, Mq_diag o, hsym] at hU
  omega

theorem n2_one (h : QuotientSystem Q S) (o : Fin 42) :
    sumFin (fun w => if Q o w = 2 then 1 else 0) = 1 := by
  have hsq := sq_row h o
  have hrow := Q_row h o
  have e : sumFin (fun w => Q o w * Q o w) =
      sumFin (fun w => Q o w + 2 * (if Q o w = 2 then 1 else 0)) :=
    sumFin_congr (fun w => sq_of_le_two (Q o w) (Q_le h o w))
  rw [sumFin_add, sumFin_mul_left] at e
  rw [e, hrow] at hsq
  omega

theorem exists_two (h : QuotientSystem Q S) (o : Fin 42) : ∃ w, Q o w = 2 := by
  have hc := n2_one h o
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

/-- Exactly one entry of each row equals 2. -/
theorem partner (h : QuotientSystem Q S) (o : Fin 42) :
    ∃ w, Q o w = 2 ∧ ∀ w', Q o w' = 2 → w' = w := by
  obtain ⟨w, hw⟩ := exists_two h o
  refine ⟨w, hw, fun w' hw' => ?_⟩
  if hne : w' = w then
    exact hne
  else
    exfalso
    have htwo := two_le_sum (fun j => if Q o j = 2 then 1 else 0) w' w hne
    rw [if_pos hw', if_pos hw] at htwo
    have hc := n2_one h o
    omega

theorem partner_unique_of (h : QuotientSystem Q S) {o w w' : Fin 42}
    (hw : Q o w = 2) (hw' : Q o w' = 2) : w = w' := by
  obtain ⟨p, _, hu⟩ := partner h o
  exact (hu w hw).trans (hu w' hw').symm

theorem q_as_bits (q : Nat) (hq : q ≤ 2) :
    q = (if q = 1 then 1 else 0) + 2 * (if q = 2 then 1 else 0) := by
  if h2 : q = 2 then
    have h1 : ¬ q = 1 := fun e => by
      rw [e] at h2
      exact absurd h2 (by decide : (1 : Nat) ≠ 2)
    rw [if_neg h1, if_pos h2, h2]
  else if h1 : q = 1 then
    rw [if_pos h1, if_neg h2, h1]
  else
    have h0 : q = 0 := by omega
    rw [h0, if_neg (by decide : ¬ (0 : Nat) = 1), if_neg (by decide : ¬ (0 : Nat) = 2)]

/-- The same row count that a non-mate partner satisfies: ten entries equal to 1. -/
theorem ones_ten (h : QuotientSystem Q S) (o : Fin 42) :
    sumFin (fun w => if Q o w = 1 then 1 else 0) = 10 := by
  have hrow := Q_row h o
  have e : sumFin (Q o) =
      sumFin (fun w => (if Q o w = 1 then 1 else 0) + 2 * (if Q o w = 2 then 1 else 0)) :=
    sumFin_congr (fun w => q_as_bits (Q o w) (Q_le h o w))
  rw [sumFin_add, sumFin_mul_left, n2_one h o] at e
  omega

/-! ## Edge pairs -/

theorem E_bit (v : Fin 7) (o : Fin 42) : E v o = 0 ∨ E v o = 1 := by
  rw [E_base]
  unfold bE
  if h : (bp (base o)).1 = v.val ∨ (bp (base o)).2 = v.val then
    rw [if_pos h]
    exact Or.inr rfl
  else
    rw [if_neg h]
    exact Or.inl rfl

theorem bE_sq (v : Fin 7) (c : Fin 21) : bE v c * bE v c = bE v c := by
  unfold bE
  if h : (bp c).1 = v.val ∨ (bp c).2 = v.val then
    rw [if_pos h]
  else
    rw [if_neg h]

theorem edge_count (o : Fin 42) : sumFin (fun v : Fin 7 => E v o) = 2 := by
  rw [sumFin_congr (fun v => E_base v o)]
  have hs : sumFin (fun v => bE v (base o)) =
      sumFin (fun v => bE v (base o) * bE v (base o)) :=
    sumFin_congr (fun v => (bE_sq v (base o)).symm)
  rw [hs]
  exact bm_diag (base o)

theorem E_mul_le (v : Fin 7) (o p : Fin 42) : E v o * E v p ≤ E v o := by
  rcases E_bit v p with e | e
  · rw [e, Nat.mul_zero]
    exact Nat.zero_le _
  · rw [e, Nat.mul_one]
    exact Nat.le_refl _

theorem Mq_le_two (o p : Fin 42) : Mq o p ≤ 2 := by
  have hle := sumFin_le (fun v => E_mul_le v o p)
  rw [edge_count o] at hle
  exact hle

theorem bm_two_eq : ∀ a b : Fin 21, bm a b = 2 → a = b := by
  decide +kernel

theorem Mq_self_mate (o : Fin 42) : Mq o (mate o) = 2 := by
  rw [Mq_mate_r o o, Mq_diag o]

theorem Mq_two_mate (o p : Fin 42) (hm : Mq o p = 2) (hne : p ≠ o) : p = mate o := by
  have hb : base o = base p := bm_two_eq (base o) (base p) (by rw [← Mq_base]; exact hm)
  rcases same_base o p hb with e | e
  · exact absurd e hne
  · exact e

/-! ## The mate entry -/

theorem Ue_on (h : QuotientSystem Q S) (o : Fin 42) (v : Fin 7) (hv : E v o = 1) :
    sumFin (fun w => E v w * Q o w) = 2 := by
  have hU := Ue_at h o v
  rw [hv] at hU
  omega

/-- Strongest uniform identity.  The defect `2 - Q o (mate o)` sits on the other
    orbits through `v`.  Type 0 and type 1 partners satisfy it.  The twin
    hypothesis is the further statement that this defect is 0 at every orbit. -/
theorem edge_defect (h : QuotientSystem Q S) (o : Fin 42) (v : Fin 7) (hv : E v o = 1) :
    Q o (mate o) +
      sumFin (fun w => if ¬ w = o ∧ ¬ w = mate o ∧ E v w = 1 then Q o w else 0) = 2 := by
  have hU := Ue_on h o v hv
  have hpt : ∀ w, E v w * Q o w =
      (if w = mate o then Q o (mate o) else 0) +
        (if ¬ w = o ∧ ¬ w = mate o ∧ E v w = 1 then Q o w else 0) := by
    intro w
    if hm : w = mate o then
      rw [hm, if_pos rfl, if_neg (fun hc => hc.2.1 rfl), E_mate v o, hv, Nat.one_mul,
        Nat.add_zero]
    else if ho : w = o then
      rw [ho, Q_diag h o, Nat.mul_zero, if_neg (fun e => mate_ne o e.symm),
        if_neg (fun hc => hc.1 rfl), Nat.zero_add]
    else if he : E v w = 1 then
      rw [he, Nat.one_mul, if_neg hm, if_pos ⟨ho, hm, rfl⟩, Nat.zero_add]
    else
      rcases E_bit v w with ez | eo
      · have hneg : ¬ (¬ w = o ∧ ¬ w = mate o ∧ E v w = 1) := fun hc => he hc.2.2
        rw [if_neg hm, if_neg hneg, ez, Nat.zero_mul, Nat.add_zero]
      · exact absurd eo he
  rw [sumFin_congr hpt, sumFin_add,
    sumFin_eq_single (mate o) (fun _ => Q o (mate o))] at hU
  exact hU

theorem exists_common_edge {o p : Fin 42} (hm : Mq o p = 1) :
    ∃ v : Fin 7, E v o = 1 ∧ E v p = 1 := by
  cases e : (List.finRange 7).find? (fun v => decide (E v o * E v p = 1)) with
  | none =>
    exfalso
    have hall := List.find?_eq_none.mp e
    have hz : Mq o p = 0 := by
      unfold Mq
      have h0 : sumFin (fun v => E v o * E v p) = sumFin (fun _ : Fin 7 => 0) := by
        apply sumFin_congr
        intro v
        have hn : ¬ E v o * E v p = 1 := fun h1 =>
          hall v (List.mem_finRange v) (decide_eq_true h1)
        if ho : E v o = 1 then
          if hp : E v p = 1 then
            exfalso
            apply hn
            rw [ho, hp]
          else
            have hz : E v p = 0 := by
              rcases E_bit v p with e0 | e1
              · exact e0
              · exact absurd e1 hp
            rw [ho, hz, Nat.mul_zero]
        else
          have hz : E v o = 0 := by
            rcases E_bit v o with e0 | e1
            · exact e0
            · exact absurd e1 ho
          rw [hz, Nat.zero_mul]
      rw [h0]
      decide
    omega
  | some v =>
    have hp : E v o * E v p = 1 :=
      of_decide_eq_true (List.find?_some (p := fun u => decide (E u o * E u p = 1)) e)
    rcases E_bit v o with eo | eo <;> rcases E_bit v p with ep | ep <;> rw [eo, ep] at hp
    · omega
    · omega
    · omega
    · exact ⟨v, eo, ep⟩

/-- A partner that shares one edge is not the mate, and the mate entry is 0. -/
theorem type1_mate_zero (h : QuotientSystem Q S) (o p : Fin 42)
    (hp : Q o p = 2) (hm : Mq o p = 1) : Q o (mate o) = 0 := by
  have hne : p ≠ mate o := fun e => by
    rw [e, Mq_self_mate o] at hm
    exact absurd hm (by decide : (2 : Nat) ≠ 1)
  obtain ⟨v, hv, hpE⟩ := exists_common_edge hm
  have hU := Ue_on h o v hv
  have hle := two_le_sum (fun w => E v w * Q o w) p (mate o) hne
  have fp : E v p * Q o p = 2 := by rw [hpE, hp]
  have fm : E v (mate o) * Q o (mate o) = Q o (mate o) := by
    rw [E_mate v o, hv, Nat.one_mul]
  rw [fp, fm, hU] at hle
  omega

/-- A partner on a disjoint edge-pair leaves the mate entry in `{0, 1}`. -/
theorem type0_mate (h : QuotientSystem Q S) (o p : Fin 42)
    (hp : Q o p = 2) (hm : Mq o p = 0) :
    Q o (mate o) = 0 ∨ Q o (mate o) = 1 := by
  have hne2 : Q o (mate o) ≠ 2 := fun hq => by
    have e : p = mate o := partner_unique_of h hp hq
    rw [e, Mq_self_mate o] at hm
    exact absurd hm (by decide : (2 : Nat) ≠ 0)
  have hle := Q_le h o (mate o)
  if h0 : Q o (mate o) = 0 then
    exact Or.inl h0
  else if h1 : Q o (mate o) = 1 then
    exact Or.inr h1
  else
    have h2 : Q o (mate o) = 2 := by omega
    exact absurd h2 hne2

/-- Every row is type 1, type 0, or mate.  The first two disjuncts are not refuted. -/
theorem partner_kind (h : QuotientSystem Q S) (o : Fin 42) :
    (∃ p, Q o p = 2 ∧ Mq o p = 1 ∧ Q o (mate o) = 0) ∨
    (∃ p, Q o p = 2 ∧ Mq o p = 0 ∧ (Q o (mate o) = 0 ∨ Q o (mate o) = 1)) ∨
    Q o (mate o) = 2 := by
  obtain ⟨p, hp, _⟩ := partner h o
  if h2 : Mq o p = 2 then
    have hpo : p ≠ o := fun e => by
      have : Q o o = 2 := by rw [e] at hp; exact hp
      rw [Q_diag h o] at this
      exact absurd this (by decide : (0 : Nat) ≠ 2)
    have e : p = mate o := Mq_two_mate o p h2 hpo
    exact Or.inr (Or.inr (by rw [← e]; exact hp))
  else if h1 : Mq o p = 1 then
    exact Or.inl ⟨p, hp, h1, type1_mate_zero h o p hp h1⟩
  else
    have h0 : Mq o p = 0 := by
      have hle := Mq_le_two o p
      omega
    exact Or.inr (Or.inl ⟨p, hp, h0, type0_mate h o p hp h0⟩)

/-! ## The odd equations do not see the partner entry -/

def gMateCheck (o : Fin 42) : Bool := G o (mate o) == 0

theorem g_mate_check : (List.finRange 42).all gMateCheck = true := by
  decide +kernel

theorem G_mate (o : Fin 42) : G o (mate o) = 0 := by
  have h : gMateCheck o = true := all_of_mem g_mate_check (List.mem_finRange o)
  unfold gMateCheck at h
  exact beq_iff_eq.mp h

theorem S_mate (h : QuotientSystem Q S) (o : Fin 42) :
    sumI (fun w => S o w * S (mate o) w) + S o (mate o) = 0 := by
  have hS := S_at h o (mate o)
  rw [if_neg (fun e => mate_ne o e.symm), G_mate o, Int.sub_zero] at hS
  have hsym : sumI (fun w => S o w * S (mate o) w) =
      sumI (fun w => S o w * S w (mate o)) :=
    sumI_congr (fun w => by rw [S_symm h w (mate o)])
  rw [hsym]
  exact hS

theorem S_zero_of_not_one (h : QuotientSystem Q S) {o o' : Fin 42} (hq : ¬ Q o o' = 1) :
    S o o' = 0 := by
  if hz : S o o' = 0 then
    exact hz
  else
    exact absurd ((Q_one h o o').2 hz) hq

theorem partner_S_zero (h : QuotientSystem Q S) (o p : Fin 42) (hp : Q o p = 2) :
    S o p = 0 :=
  S_zero_of_not_one h (fun e => by rw [e] at hp; exact absurd hp (by decide : (1 : Nat) ≠ 2))

/-- Mate entry 0 and mate entry 2 give the same `(S)` equation at `(o, mate o)`. -/
theorem S_mate_of_not_one (h : QuotientSystem Q S) (o : Fin 42) (hq : ¬ Q o (mate o) = 1) :
    sumI (fun w => S o w * S (mate o) w) = 0 := by
  have hS := S_mate h o
  rw [S_zero_of_not_one h hq, Int.add_zero] at hS
  exact hS

/-! ## The odd common-neighbour count, without a parity -/

theorem meet_common (h : QuotientSystem Q S) (x y : Fin 42) (hne : x ≠ y) (hm : Mq x y = 1) :
    sumFin (fun w => Q x w * Q w y) + Q x y = 3 := by
  have hU := U_at h x y
  rw [if_neg hne, hm] at hU
  omega

/-- This is 3, hence odd, whenever the meeting entry vanishes.  `Z2NoTwin.no_twin`
    makes the same count even only after every partner is the mate.  That
    hypothesis is not available, and this identity does not exclude a non-mate
    partner. -/
theorem meet_common_zero (h : QuotientSystem Q S) (x y : Fin 42) (hne : x ≠ y)
    (hm : Mq x y = 1) (hq : Q x y = 0) :
    sumFin (fun w => Q x w * Q w y) = 3 := by
  have hU := meet_common h x y hne hm
  rw [hq] at hU
  omega

/-! ## Axiom audit -/

#print axioms Q_le
#print axioms Q_diag
#print axioms Q_symm
#print axioms Q_row
#print axioms U_at
#print axioms Ue_at
#print axioms S_symm
#print axioms S_at
#print axioms Q_one
#print axioms sq_row
#print axioms n2_one
#print axioms exists_two
#print axioms partner
#print axioms partner_unique_of
#print axioms q_as_bits
#print axioms ones_ten
#print axioms E_bit
#print axioms bE_sq
#print axioms edge_count
#print axioms E_mul_le
#print axioms Mq_le_two
#print axioms bm_two_eq
#print axioms Mq_self_mate
#print axioms Mq_two_mate
#print axioms Ue_on
#print axioms edge_defect
#print axioms exists_common_edge
#print axioms type1_mate_zero
#print axioms type0_mate
#print axioms partner_kind
#print axioms g_mate_check
#print axioms G_mate
#print axioms S_mate
#print axioms S_zero_of_not_one
#print axioms partner_S_zero
#print axioms S_mate_of_not_one
#print axioms meet_common
#print axioms meet_common_zero

end Z2QuotientMate
end Matrix99
