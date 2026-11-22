/-
  Conway/Z2KNonEmptyRules.lean

  Missing rule lemmas for the K ≠ ∅ engines (audit 2026-11-22, scratch/kne_audit_20261122/RULES.md).

  * `row_sum_B_Q`: for `u ∈ B = {z ≥ 22 : Q o1 z = 1}`, `Σ_{z ∈ B} Q u z = 3`
    (the B-analogue of `row_sum_A_Q`; used by the engines' `rem_q = 3`, `b_deg ≤ 3` rules).
  * `Q_two_B_Mq`: for `u, v ∈ B`, `Q u v = 2 → Mq u v ≤ 1` (engines' `Mq[w][wk] < 2` rule).
-/
import Conway.Z2KNonEmptyReduction

namespace Matrix99
namespace Z2KNonEmptyRules
open Z2Quotient Z2KNonEmptyReduction ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr)

variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

/-- `Q|_{B,B}` has row sum 3.  PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem row_sum_B_Q (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (u : Fin 42) (hu22 : 22 ≤ u.val) (huB : Q o1 u = 1) :
    sumFin (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o1 z = 1 then Q u z else 0) = 3 := by
  have hU := h.2.2.2.2.1 o1 u
  have hne : o1 ≠ u := fun e => by have : 1 = u.val := congrArg Fin.val e; omega
  have hmq := (D01_geom u hu22).2.2.2.1
  rw [if_neg hne, huB, hmq] at hU
  have hQ0u : Q o0 u = 0 := by have := S1_D01 h hK u hu22; omega
  have hK1 : Q o1 o0 = 2 := by rw [h.2.2.1, hK]
  have heq : sumFin (fun w : Fin 42 => Q o1 w * Q w u) =
      sumFin (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o1 z = 1 then Q u z else 0) := by
    apply sumFin_congr; intro z
    if h0 : z = o0 then
      subst h0
      rw [h.2.2.1 u o0, hQ0u, Nat.mul_zero, if_neg (fun hp => by have : (0 : Nat) ≥ 22 := hp.1; omega)]
    else if h1 : z = o1 then
      subst h1; rw [h.2.1, if_neg (fun hp => by have : (1 : Nat) ≥ 22 := hp.1; omega)]
      exact Nat.zero_mul _
    else if h22 : 22 ≤ z.val then
      have hle := (Q01_le_one_D01 h hK z h22).2
      if hzB : Q o1 z = 1 then
        rw [if_pos ⟨h22, hzB⟩, hzB, Nat.one_mul, h.2.2.1]
      else
        have hz0 : Q o1 z = 0 := by omega
        rw [if_neg (fun hp => hzB hp.2), hz0]; exact Nat.zero_mul _
    else
      have hx1 : 2 ≤ z.val := by
        have a : z.val ≠ 0 := fun e => h0 (Fin.ext e)
        have b : z.val ≠ 1 := fun e => h1 (Fin.ext e)
        omega
      rw [Q1_R_zero h hK z hx1 (by omega), if_neg (fun hp => h22 hp.1)]; exact Nat.zero_mul _
  rw [← heq]; omega

theorem mq_le_two : ∀ o x : Fin 42, Mq o x ≤ 2 := by decide +kernel

/-- Inside `B`, a `Q = 2` pair is not a pair of mates.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem Q_two_B_Mq (h : QuotientSystem Q S) (u v : Fin 42)
    (huB : Q o1 u = 1) (hvB : Q o1 v = 1) (h2 : Q u v = 2) : Mq u v ≤ 1 := by
  have hle : Mq u v ≤ 2 := mq_le_two u v
  if hm : Mq u v = 2 then
    have := no_internal_K_edge h o1 u v (by omega) (by omega) hm
    omega
  else omega

#print axioms row_sum_B_Q
#print axioms Q_two_B_Mq

end Z2KNonEmptyRules
end Matrix99
