-- Status (2026-11-14): mate_law, mate_law_residual PROVED (choice-free), axioms [propext, Quot.sound].
-- Source: scratch/il_signed_20261114/ILMateLaw.lean (coordinator-audited; recompiled). Removes no K-type of r00-r07.

/-
  scratch/il_signed_20261114/ILMateLaw.lean  (route IL, signed level; not a tracked file)

  Law M (mate law).  Let o and mate o be the two orbits over an edge-pair through the matching
  edge v, and let w ≠ w' be two orbits over edge-pairs through v.  In a `QuotientSystem Q S`
  the four entries Q o w, Q o w', Q (mate o) w, Q (mate o) w' are never all equal to 1.

  Proof.  (Ue) at (o, v) leaves mass 2 on the orbits through v, used up by w and w', so S o x = 0
  for every other x through v; (So) at (o, v) then reads g_v(w) S(o,w) + g_v(w') S(o,w') = 0.
  The same holds for mate o.  (U) at (o, mate o) (Mq = 2) gives Σ_x Q(o,x) Q(x, mate o) +
  Q(o, mate o) = 2, used up by w and w', so Q(o, mate o) = 0 and no other x is common.  (S) at
  (o, mate o) (G = 0) then reads S(o,w) S(mate o,w) + S(o,w') S(mate o,w') = 0, while the two
  (So) relations make the two products equal and nonzero.

  The law involves only the rows of o and mate o (and their entries at w, w'), i.e. it lives on
  the rows of one line.  It is a consequence of the odd part: even models of Lead 1
  (scratch/il_20261113) that satisfy the even equations and row type-parity violate it.

  Status: every theorem below is PROVED (choice-free) exactly when its `#print axioms` line at
  the end is a subset of [propext, Quot.sound].
-/
import Conway.Z2QuotientMate
import Conway.Z2QuotientMod7

namespace Matrix99
namespace ILMateLaw
open ConwayOrbit
open Z2Quotient Z2TwinQuotient Z2QuotientMate Z2Block
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_le sumFin_split
  sumFin_elem_le)

/-! ## Sums -/

theorem three_le_sum {n : Nat} (f : Fin n → Nat) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : f a + f b + f c ≤ sumFin f := by
  have hs := sumFin_split f (fun j => j = a)
  have h1 : sumFin (fun j => if j = a then f j else 0) = f a := sumFin_eq_single a f
  have h2 := two_le_sum (fun j => if ¬ j = a then f j else 0) b c hbc
  rw [if_pos (fun e => hab e.symm), if_pos (fun e => hac e.symm)] at h2
  omega

theorem rest_zero {n : Nat} (f : Fin n → Nat) (a b : Fin n) (hab : a ≠ b)
    (hs : sumFin f ≤ f a + f b) (x : Fin n) (hxa : x ≠ a) (hxb : x ≠ b) : f x = 0 := by
  have := three_le_sum f a b x hab (fun e => hxa e.symm) (fun e => hxb e.symm)
  omega

theorem sumI_two {n : Nat} (f : Fin n → Int) (a b : Fin n) (hab : a ≠ b)
    (h0 : ∀ x, x ≠ a → x ≠ b → f x = 0) : sumI f = f a + f b := by
  have e : ∀ j, f j = (if j = a then f a else 0) + (if j = b then f b else 0) := by
    intro j
    if ha : j = a then
      rw [if_pos ha, if_neg (fun e => hab (ha.symm.trans e)), ha, Int.add_zero]
    else if hb : j = b then
      rw [if_neg ha, if_pos hb, hb, Int.zero_add]
    else
      rw [if_neg ha, if_neg hb, h0 j ha hb, Int.add_zero]
  rw [sumI_congr e, Z2QuotientMod7.sumI_add (fun j => if j = a then f a else 0)
    (fun j => if j = b then f b else 0), Z2QuotientMod7.sumI_single,
    Z2QuotientMod7.sumI_single]

/-! ## The signs g on the edge-pairs through an edge (kernel table) -/

def gCheck (v : Fin 7) (w : Fin 42) : Bool :=
  if E v w == 1 then (g v w == 1 || g v w == -1) else g v w == 0

/-- Kernel check: g_v(w) = ±1 when w lies over v, and 0 otherwise. -/
theorem g_check :
    (List.finRange 7).all (fun v => (List.finRange 42).all (gCheck v)) = true := by
  decide +kernel

theorem gCheck_of (v : Fin 7) (w : Fin 42) : gCheck v w = true := by
  have h0 := all_of_mem (p := fun v => (List.finRange 42).all (gCheck v)) g_check
    (List.mem_finRange v)
  exact all_of_mem (p := gCheck v) h0 (List.mem_finRange w)

theorem g_pm (v : Fin 7) (w : Fin 42) (hw : E v w = 1) : g v w = 1 ∨ g v w = -1 := by
  have h := gCheck_of v w
  unfold gCheck at h
  rw [if_pos (beq_iff_eq.mpr hw)] at h
  cases h1 : (g v w == 1) with
  | true => exact Or.inl (beq_iff_eq.mp h1)
  | false =>
    rw [h1, Bool.false_or] at h
    exact Or.inr (beq_iff_eq.mp h)

theorem g_zero (v : Fin 7) (w : Fin 42) (hw : E v w = 0) : g v w = 0 := by
  have h := gCheck_of v w
  unfold gCheck at h
  rw [if_neg (fun e => by rw [beq_iff_eq.mp e] at hw; exact absurd hw (by decide))] at h
  exact beq_iff_eq.mp h

/-! ## The arithmetic core -/

theorem pm_core (a b c d p q : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1)
    (e1 : p * a + q * b = 0) (e2 : p * c + q * d = 0) (e3 : a * c + b * d = 0) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    revert e1 e2 e3 <;> decide

/-! ## Law M -/

section law
variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

theorem S_pm (h : QuotientSystem Q S) {o x : Fin 42} (hq : Q o x = 1) :
    S o x = 1 ∨ S o x = -1 := by
  have hne := (Q_one h o x).1 hq
  rcases h.2.2.2.2.2.2.1 o x with e | e | e
  · exact Or.inr e
  · exact absurd e hne
  · exact Or.inl e

/-- (Ue) at an orbit p over v whose entries at w ≠ w' (both over v) are 1: no other orbit over
    v carries mass.  PROVED (choice-free) iff its axiom line is ⊆ [propext, Quot.sound]. -/
theorem line_rest (h : QuotientSystem Q S) {v : Fin 7} {p w w' : Fin 42} (hp : E v p = 1)
    (hw : E v w = 1) (hw' : E v w' = 1) (hww : w ≠ w') (h1 : Q p w = 1) (h2 : Q p w' = 1)
    (x : Fin 42) (hxw : x ≠ w) (hxw' : x ≠ w') : E v x * Q p x = 0 := by
  have hL := Ue_at h p v
  rw [hp] at hL
  have hs : sumFin (fun y => E v y * Q p y) ≤ E v w * Q p w + E v w' * Q p w' := by
    rw [hw, hw', h1, h2]
    omega
  exact rest_zero (fun y => E v y * Q p y) w w' hww hs x hxw hxw'

/-- (So) at (p, v) reduced to w and w'.
    PROVED (choice-free) iff its axiom line is ⊆ [propext, Quot.sound]. -/
theorem so_two (h : QuotientSystem Q S) {v : Fin 7} {p w w' : Fin 42} (hp : E v p = 1)
    (hw : E v w = 1) (hw' : E v w' = 1) (hww : w ≠ w') (h1 : Q p w = 1) (h2 : Q p w' = 1) :
    g v w * S p w + g v w' * S p w' = 0 := by
  have hSo := h.2.2.2.2.2.2.2.2.2.1 p v
  have h0 : ∀ x, x ≠ w → x ≠ w' → g v x * S p x = 0 := by
    intro x hxw hxw'
    rcases E_bit v x with e | e
    · rw [g_zero v x e, Int.zero_mul]
    · have hz := line_rest h hp hw hw' hww h1 h2 x hxw hxw'
      rw [e, Nat.one_mul] at hz
      rw [S_zero_of_not_one h (o := p) (o' := x)
        (fun e1 => by rw [hz] at e1; exact absurd e1 (by decide)), Int.mul_zero]
  rw [sumI_two (fun x => g v x * S p x) w w' hww h0] at hSo
  exact hSo

/-- **Law M.**  For an orbit o over v, its mate, and two distinct orbits w, w' over v, the
    entries Q o w, Q o w', Q (mate o) w, Q (mate o) w' are not all 1.
    PROVED (choice-free) iff its axiom line is ⊆ [propext, Quot.sound]. -/
theorem mate_law (h : QuotientSystem Q S) {v : Fin 7} {o w w' : Fin 42} (hv : E v o = 1)
    (hw : E v w = 1) (hw' : E v w' = 1) (hww : w ≠ w') (h1 : Q o w = 1) (h2 : Q o w' = 1)
    (h3 : Q (mate o) w = 1) (h4 : Q (mate o) w' = 1) : False := by
  have hv' : E v (mate o) = 1 := by rw [E_mate]; exact hv
  have e1 := so_two h hv hw hw' hww h1 h2
  have e2 := so_two h hv' hw hw' hww h3 h4
  -- (U) at (o, mate o)
  have hU := U_at h o (mate o)
  rw [if_neg (fun e => mate_ne o e.symm), Mq_self_mate] at hU
  have t1 : Q o w * Q w (mate o) = 1 := by rw [Q_symm h w (mate o), h1, h3]
  have t2 : Q o w' * Q w' (mate o) = 1 := by rw [Q_symm h w' (mate o), h2, h4]
  have hlow := two_le_sum (fun x => Q o x * Q x (mate o)) w w' hww
  rw [t1, t2] at hlow
  have hq0 : Q o (mate o) = 0 := by omega
  have hs : sumFin (fun x => Q o x * Q x (mate o)) ≤
      Q o w * Q w (mate o) + Q o w' * Q w' (mate o) := by
    rw [t1, t2]
    omega
  -- (S) at (o, mate o)
  have hS := S_mate h o
  rw [S_zero_of_not_one h (o := o) (o' := mate o)
    (fun e => by rw [hq0] at e; exact absurd e (by decide)), Int.add_zero] at hS
  have h0 : ∀ x, x ≠ w → x ≠ w' → S o x * S (mate o) x = 0 := by
    intro x hxw hxw'
    have hz := rest_zero (fun y => Q o y * Q y (mate o)) w w' hww hs x hxw hxw'
    rcases Nat.mul_eq_zero.mp hz with z | z
    · rw [S_zero_of_not_one h (o := o) (o' := x)
        (fun e => by rw [z] at e; exact absurd e (by decide)), Int.zero_mul]
    · rw [Q_symm h x (mate o)] at z
      rw [S_zero_of_not_one h (o := mate o) (o' := x)
        (fun e => by rw [z] at e; exact absurd e (by decide)), Int.mul_zero]
  rw [sumI_two (fun x => S o x * S (mate o) x) w w' hww h0] at hS
  exact pm_core (S o w) (S o w') (S (mate o) w) (S (mate o) w') (g v w) (g v w')
    (S_pm h h1) (S_pm h h2) (S_pm h h3) (S_pm h h4) (g_pm v w hw) (g_pm v w' hw') e1 e2 hS

/-- Law M for flip-invariant Conway residuals, through `quotient_forward`.
    PROVED (choice-free) iff its axiom line is ⊆ [propext, Quot.sound]. -/
theorem mate_law_residual {X : Matrix 84 84} (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) {v : Fin 7} {o w w' : Fin 42}
    (hv : E v o = 1) (hw : E v w = 1) (hw' : E v w' = 1) (hww : w ≠ w')
    (h1 : Z2Quotient.Q X o w = 1) (h2 : Z2Quotient.Q X o w' = 1)
    (h3 : Z2Quotient.Q X (mate o) w = 1) (h4 : Z2Quotient.Q X (mate o) w' = 1) : False :=
  mate_law (quotient_forward hX hinv) hv hw hw' hww h1 h2 h3 h4

end law

end ILMateLaw
end Matrix99

#print axioms Matrix99.ILMateLaw.three_le_sum
#print axioms Matrix99.ILMateLaw.rest_zero
#print axioms Matrix99.ILMateLaw.sumI_two
#print axioms Matrix99.ILMateLaw.g_check
#print axioms Matrix99.ILMateLaw.g_pm
#print axioms Matrix99.ILMateLaw.g_zero
#print axioms Matrix99.ILMateLaw.pm_core
#print axioms Matrix99.ILMateLaw.line_rest
#print axioms Matrix99.ILMateLaw.so_two
#print axioms Matrix99.ILMateLaw.mate_law
#print axioms Matrix99.ILMateLaw.mate_law_residual
