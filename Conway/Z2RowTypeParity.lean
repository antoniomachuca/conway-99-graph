-- Status (2026-11-14): row_type_parity PROVED (choice-free), axioms [propext, Quot.sound].
-- Source: scratch/il_20261113/RowTypeParity.lean (coordinator-audited; recompiled). Removes no K-type of r00-r07.

import Conway.Z2QuotientSpectrum

/-!
# Row type-parity law of a quotient system (prompt 50, route IL, Lead 1)

For a `QuotientSystem Q S` and an orbit `o`, the number of orbits `w` of type 0
(`tsum w ≠ 0`, i.e. the two points of `rep w` have the same position on their lines) with
`Q o w = 1` is even.  It follows from `Σ_w g i w * S o w = 0` summed over the seven lines.

The law only uses the odd conjunct (So), the range of S and the link Q = 1 ↔ S ≠ 0.  It is a
condition on Q alone, so it can be added to even-part encodings.  It excludes no K-type.
-/

namespace Matrix99
namespace ILRowParity
open Z2Quotient
open Z2QuotientSpectrum
open ConwayOrbit

/-- `tsum w = Σ_i g i w`: ±2 for an orbit of type 0, 0 for an orbit of type 1. -/
def tsum (w : Fin 42) : Int := sumI (fun i : Fin 7 => g i w)

/-- PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem tsum_range : ∀ w : Fin 42, tsum w = -2 ∨ tsum w = 0 ∨ tsum w = 2 := by
  decide +kernel

/-- `Σ_w tsum w * S o w = 0`.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem row_type_sum {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) :
    sumI (fun w => tsum w * S o w) = 0 := by
  have h1 : sumI (fun w => tsum w * S o w)
      = sumI (fun w => sumI (fun i : Fin 7 => g i w * S o w)) :=
    sumI_congr (fun w => (sumI_mul_right (fun i : Fin 7 => g i w) (S o w)).symm)
  have h3 : sumI (fun w => sumI (fun i : Fin 7 => g i w * S o w))
      = sumI (fun i : Fin 7 => sumI (fun w => g i w * S o w)) :=
    sumI_swap (fun (w : Fin 42) (i : Fin 7) => g i w * S o w)
  have h2 : sumI (fun i : Fin 7 => sumI (fun w => g i w * S o w))
      = sumI (fun _ : Fin 7 => (0 : Int)) :=
    sumI_congr (fun i => sys_So h o i)
  exact h1.trans (h3.trans (h2.trans sumI_zero))

theorem prod_range (t s : Int) (ht : t = -2 ∨ t = 0 ∨ t = 2) (hs : s = -1 ∨ s = 0 ∨ s = 1) :
    t * s = -2 ∨ t * s = 0 ∨ t * s = 2 := by
  rcases ht with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> decide

theorem core2 (x : Int) (hx : x = -2 ∨ x = 0 ∨ x = 2) :
    x = 2 * (((if x = 0 then 0 else 1 : Nat)) : Int) - 4 * (if x = -2 then (1 : Int) else 0) := by
  rcases hx with rfl | rfl | rfl <;> decide

/-- If `a j = 2 c j - 4 d j` and `Σ a = 0`, then `Σ c` is even. -/
theorem even_of_sum {n : Nat} (a : Fin n → Int) (c : Fin n → Nat) (d : Fin n → Int)
    (hpt : ∀ j, a j = 2 * (c j : Int) - 4 * d j) (h0 : sumI a = 0) : sumFin c % 2 = 0 := by
  have h1 : sumI a = sumI (fun j => 2 * (c j : Int) - 4 * d j) := sumI_congr hpt
  have e1 : sumI (fun j => 2 * (c j : Int) - 4 * d j)
      = sumI (fun j => 2 * (c j : Int)) - sumI (fun j => 4 * d j) :=
    Matrix99.Z2QuotientSpectrum.sumI_sub (fun j => 2 * (c j : Int)) (fun j => 4 * d j)
  have e2 : sumI (fun j => 2 * (c j : Int)) = 2 * sumI (fun j => (c j : Int)) :=
    sumI_mul_left 2 (fun j => (c j : Int))
  have e3 : sumI (fun j => 4 * d j) = 4 * sumI d := sumI_mul_left 4 d
  have e4 : sumI (fun j => (c j : Int)) = (sumFin c : Int) := sumI_coe c
  rw [h0] at h1
  rw [e1, e2, e3, e4] at h1
  omega

/-- Odd form: the number of `w` with `tsum w * S o w ≠ 0` is even.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem row_type_parity_S {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) :
    sumFin (fun w => if tsum w * S o w = 0 then 0 else 1) % 2 = 0 :=
  even_of_sum (fun w => tsum w * S o w) (fun w => if tsum w * S o w = 0 then 0 else 1)
    (fun w => if tsum w * S o w = -2 then 1 else 0)
    (fun w => core2 _ (prod_range _ _ (tsum_range w) (sys_Srange h o w)))
    (row_type_sum h o)

/-- `[w of type 0 and Q o w = 1]`. -/
def ind0 (Q : Fin 42 → Fin 42 → Nat) (o w : Fin 42) : Nat :=
  if tsum w = 0 then 0 else if Q o w = 1 then 1 else 0

theorem ind0_eq {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o w : Fin 42) :
    (if tsum w * S o w = 0 then 0 else 1) = ind0 Q o w := by
  unfold ind0
  rcases Decidable.em (tsum w = 0) with ht | ht
  · have e1 : tsum w * S o w = 0 := by rw [ht, Int.zero_mul]
    exact (if_pos e1).trans (if_pos ht).symm
  · rcases Decidable.em (Q o w = 1) with hq | hq
    · have hs : S o w ≠ 0 := (sys_link h o w).mp hq
      have e1 : ¬ tsum w * S o w = 0 := fun e => (Int.mul_eq_zero.mp e).elim ht hs
      exact (if_neg e1).trans ((if_neg ht).trans (if_pos hq)).symm
    · have hs : S o w = 0 :=
        Decidable.not_not.mp (fun hne => hq ((sys_link h o w).mpr hne))
      have e1 : tsum w * S o w = 0 := by rw [hs, Int.mul_zero]
      exact (if_pos e1).trans ((if_neg ht).trans (if_neg hq)).symm

/-- Row type-parity law: in every row of the even part of a quotient system, the number of
    orbits of type 0 with `Q o w = 1` is even.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem row_type_parity {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) :
    sumFin (fun w => ind0 Q o w) % 2 = 0 :=
  even_of_sum (fun w => tsum w * S o w) (fun w => ind0 Q o w)
    (fun w => if tsum w * S o w = -2 then 1 else 0)
    (fun w => by
      have e := core2 _ (prod_range _ _ (tsum_range w) (sys_Srange h o w))
      rw [ind0_eq h o w] at e
      exact e)
    (row_type_sum h o)

end ILRowParity
end Matrix99

#print axioms Matrix99.ILRowParity.tsum_range
#print axioms Matrix99.ILRowParity.row_type_sum
#print axioms Matrix99.ILRowParity.row_type_parity_S
#print axioms Matrix99.ILRowParity.row_type_parity
