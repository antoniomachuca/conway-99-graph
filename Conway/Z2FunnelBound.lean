/-
  Conway/Z2FunnelBound.lean (from scratch/hz2_global_20261114/lean/FunnelBound.lean; note 71 §3)

  P1 of scratch/hz2_global_20261114/PROMPT.md: the collision bound 2τ + s⁺ + |s⁻| ≤ 4 of
  scratch/l2_bridge_orchestrator_20261114/Z2Layer2Bridge.lean (uncommitted scratch; Part 6, stated there for free
  integers d₊, d₋ ≥ 0) holds in every `QuotientSystem Q S`.  The funnel degrees are the two
  half-sums of (Ue) and (So) on line k outside the funnel; each term Q ± g S is ≥ 0, and the
  partner term (Q = 2, S = 0) contributes 2 to both.

  Hence `collision_obstruction` can exclude no quotient system: it is a consequence of the
  fields `quotient_Ue`, `quotient_So`, `Q_le_two`, `S ∈ {-1,0,1}` and `Q = 1 ↔ S ≠ 0`.
-/
import Conway.Z2Quotient

namespace Matrix99
namespace Z2Quotient
namespace FunnelBound
open ConwayOrbit

/-- PROVED (choice-free); see the axiom lines at the end. -/
theorem list_sum_le {α : Type} (l : List α) (f h : α → Int) (hle : ∀ x, f x ≤ h x) :
    (l.map f).sum ≤ (l.map h).sum := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Int.add_le_add (hle x) ih

theorem sumI_le {n : Nat} (f h : Fin n → Int) (hle : ∀ x, f x ≤ h x) : sumI f ≤ sumI h :=
  list_sum_le _ f h hle

theorem list_sum_add {α : Type} (l : List α) (f h : α → Int) :
    (l.map (fun x => f x + h x)).sum = (l.map f).sum + (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, ih]
    omega

theorem sumI_add' {n : Nat} (f h : Fin n → Int) :
    sumI (fun x => f x + h x) = sumI f + sumI h := list_sum_add _ f h

theorem list_sum_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => exact (Int.mul_zero c).symm
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Int.mul_add]

theorem sumI_mul_left' {n : Nat} (c : Int) (f : Fin n → Int) :
    sumI (fun x => c * f x) = c * sumI f := list_sum_mul_left _ c f

theorem list_sum_coe {α : Type} (l : List α) (f : α → Nat) :
    (l.map (fun x => (f x : Int))).sum = ((l.map f).sum : Int) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Int.natCast_add]

theorem sumI_coe' {n : Nat} (f : Fin n → Nat) : sumI (fun x => (f x : Int)) = (sumFin f : Int) :=
  list_sum_coe _ f

/-- Line incidence is 0/1, and the sign g k w vanishes off line k and is ±1 on it.
    Kernel checks over Fin 7 × Fin 42. -/
theorem E_01 : ∀ (k : Fin 7) (w : Fin 42), E k w = 0 ∨ E k w = 1 := by decide +kernel

theorem g_zero_of_E : ∀ (k : Fin 7) (w : Fin 42), E k w = 0 → g k w = 0 := by decide +kernel

theorem g_pm_of_E1 : ∀ (k : Fin 7) (w : Fin 42), E k w = 1 → g k w = -1 ∨ g k w = 1 := by
  decide +kernel

/-- The termwise inequality behind both funnel degrees.  `F` marks the funnel, `ε = ±1`. -/
theorem term_le {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) (k : Fin 7) (F : Fin 42 → Bool) (ε : Int)
    (hε : ε = 1 ∨ ε = -1) (w : Fin 42) :
    (if E k w = 1 ∧ F w = true then (Q o w : Int) + ε * (g k w * S o w) else 0) +
      (if E k w = 1 ∧ F w = false ∧ Q o w = 2 then 2 else 0) ≤
      ((E k w * Q o w : Nat) : Int) + ε * (g k w * S o w) := by
  have hQ2 : Q o w ≤ 2 := h.1 o w
  have hS : S o w = -1 ∨ S o w = 0 ∨ S o w = 1 := h.2.2.2.2.2.2.1 o w
  have hQ1 : Q o w = 1 ↔ S o w ≠ 0 := h.2.2.2.2.2.2.2.2.2.2 o w
  have hS0 : Q o w ≠ 1 → S o w = 0 := fun hq => by
    rcases hS with s | s | s
    · exact absurd (hQ1.2 (by rw [s]; decide)) hq
    · exact s
    · exact absurd (hQ1.2 (by rw [s]; decide)) hq
  rcases E_01 k w with he | he
  · have hg := g_zero_of_E k w he
    have n1 : ¬ (E k w = 1 ∧ F w = true) := fun c => by rw [he] at c; exact absurd c.1 (by decide)
    have n2 : ¬ (E k w = 1 ∧ F w = false ∧ Q o w = 2) := fun c => by
      rw [he] at c; exact absurd c.1 (by decide)
    rw [if_neg n1, if_neg n2, hg, he, Nat.zero_mul, Int.zero_mul, Int.mul_zero]
    exact Int.le_refl _
  · have rhs : ((E k w * Q o w : Nat) : Int) = (Q o w : Int) := by rw [he, Nat.one_mul]
    rw [rhs]
    if hF : F w = true then
      have p1 : E k w = 1 ∧ F w = true := ⟨he, hF⟩
      have n2 : ¬ (E k w = 1 ∧ F w = false ∧ Q o w = 2) := fun c => by
        rw [hF] at c; exact Bool.noConfusion c.2.1
      rw [if_pos p1, if_neg n2, Int.add_zero]
      exact Int.le_refl _
    else
      have hF' : F w = false := by
        cases c : F w with
        | true => exact absurd c hF
        | false => rfl
      have n1 : ¬ (E k w = 1 ∧ F w = true) := fun c => hF c.2
      rw [if_neg n1, Int.zero_add]
      have hg := g_pm_of_E1 k w he
      rcases Nat.lt_or_ge (Q o w) 2 with hl | hge
      · have n2 : ¬ (E k w = 1 ∧ F w = false ∧ Q o w = 2) := fun c => by
          have := c.2.2; omega
        rw [if_neg n2]
        rcases Nat.lt_or_ge (Q o w) 1 with h0 | h1
        · have hq0 : Q o w = 0 := by omega
          have hs0 : S o w = 0 := hS0 (by omega)
          rw [hs0, hq0, Int.mul_zero, Int.mul_zero]
          exact Int.le_refl 0
        · have hq1 : Q o w = 1 := by omega
          rw [hq1]
          rcases hε with e | e <;> rcases hg with g1 | g1 <;> rcases hS with s | s | s <;>
            rw [e, g1, s] <;> decide
      · have hq2 : Q o w = 2 := by omega
        have p2 : E k w = 1 ∧ F w = false ∧ Q o w = 2 := ⟨he, hF', hq2⟩
        have hs0 : S o w = 0 := hS0 (by omega)
        rw [if_pos p2, hs0, hq2, Int.mul_zero, Int.mul_zero]
        exact Int.le_refl _

/-- **Funnel bound in every quotient system.**  For an orbit o, a line k, a funnel F ⊆ line k
    and a sign ε = ±1: s⁺ + ε s⁻ + 2 τ ≤ 4 - 2 E k o, where s⁺, s⁻ are the Q- and the signed
    g_k S-mass of row o on the funnel, and τ counts partner entries (Q = 2) on line k outside
    the funnel.  PROVED (choice-free); axiom line at the end. -/
theorem funnel_bound {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) (k : Fin 7) (F : Fin 42 → Bool) (ε : Int)
    (hε : ε = 1 ∨ ε = -1) :
    sumI (fun w => if E k w = 1 ∧ F w = true then (Q o w : Int) else 0) +
      ε * sumI (fun w => if E k w = 1 ∧ F w = true then g k w * S o w else 0) +
      2 * sumI (fun w => if E k w = 1 ∧ F w = false ∧ Q o w = 2 then 1 else 0) ≤
      4 - 2 * (E k o : Int) := by
  have hUe : sumFin (fun w => E k w * Q o w) + 2 * E k o = 4 := h.2.2.2.2.2.1 o k
  have hSo : sumI (fun w => g k w * S o w) = 0 := by
    have := h.2.2.2.2.2.2.2.2.2.1 o k
    exact this
  have hsum := sumI_le _ _ (term_le h o k F ε hε)
  rw [sumI_add', sumI_add', sumI_coe', sumI_mul_left', hSo, Int.mul_zero, Int.add_zero] at hsum
  have e1 : sumI (fun w => if E k w = 1 ∧ F w = true then (Q o w : Int) + ε * (g k w * S o w)
      else 0) =
      sumI (fun w => if E k w = 1 ∧ F w = true then (Q o w : Int) else 0) +
        ε * sumI (fun w => if E k w = 1 ∧ F w = true then g k w * S o w else 0) := by
    rw [← sumI_mul_left', ← sumI_add']
    apply sumI_congr
    intro w
    if c : E k w = 1 ∧ F w = true then
      rw [if_pos c, if_pos c, if_pos c]
    else
      rw [if_neg c, if_neg c, if_neg c, Int.mul_zero, Int.add_zero]
  have e2 : sumI (fun w => if E k w = 1 ∧ F w = false ∧ Q o w = 2 then (2 : Int) else 0) =
      2 * sumI (fun w => if E k w = 1 ∧ F w = false ∧ Q o w = 2 then 1 else 0) := by
    rw [← sumI_mul_left']
    apply sumI_congr
    intro w
    if c : E k w = 1 ∧ F w = false ∧ Q o w = 2 then
      rw [if_pos c, if_pos c]; rfl
    else
      rw [if_neg c, if_neg c]; rfl
  rw [e1, e2] at hsum
  have hc : ((sumFin (fun w => E k w * Q o w) : Nat) : Int) = 4 - 2 * (E k o : Int) := by
    omega
  rw [hc] at hsum
  exact hsum

/-- The bridge's form: 2τ + s⁺ + |s⁻| ≤ 4 (both signs), for o off line k. -/
theorem collision_bound {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) (k : Fin 7) (hko : E k o = 0) (F : Fin 42 → Bool) :
    let sp := sumI (fun w => if E k w = 1 ∧ F w = true then (Q o w : Int) else 0)
    let sm := sumI (fun w => if E k w = 1 ∧ F w = true then g k w * S o w else 0)
    let tau := sumI (fun w => if E k w = 1 ∧ F w = false ∧ Q o w = 2 then 1 else 0)
    2 * tau + sp + sm ≤ 4 ∧ 2 * tau + sp - sm ≤ 4 := by
  intro sp sm tau
  have a := funnel_bound h o k F 1 (Or.inl rfl)
  have b := funnel_bound h o k F (-1) (Or.inr rfl)
  rw [hko] at a b
  refine ⟨?_, ?_⟩
  · have : (1 : Int) * sm = sm := Int.one_mul sm
    omega
  · have : (-1 : Int) * sm = -sm := Int.neg_one_mul sm
    omega

end FunnelBound
end Z2Quotient
end Matrix99

#print axioms Matrix99.Z2Quotient.FunnelBound.E_01
#print axioms Matrix99.Z2Quotient.FunnelBound.g_zero_of_E
#print axioms Matrix99.Z2Quotient.FunnelBound.g_pm_of_E1
#print axioms Matrix99.Z2Quotient.FunnelBound.term_le
#print axioms Matrix99.Z2Quotient.FunnelBound.funnel_bound
#print axioms Matrix99.Z2Quotient.FunnelBound.collision_bound
