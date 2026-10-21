import Conway.Z2PartnerStructure
import Conway.Z2Twin
import Conway.Z2NoTwin

/-!
Composition of the case split with the kernel partner-reuse exclusions.
`noInvolution_of_cnf12` uses `Z2NoTwin.noInvolution_iff_case10`: the remaining
obligations are the twelve case-1/case-0 CNFs of `remainingSubcases10`.
`noInvolution_of_cnf13` is the earlier route through the twin split, which also
needs the all-twin CNF `cnfZ2T`.  The CNF refutations and hZ2 remain PENDING.
-/

namespace Matrix99
namespace Z2Block

/-- The remaining normalized case-1 and case-0 configurations. -/
def remainingSubcases10 : List (Fin 84 × Fin 84 × Fin 84) :=
  remainingSubcases.filter fun c => !(c.1 == cn2)

/-- PROVED (choice-free): axioms [propext]. -/
theorem remainingSubcases10_length : remainingSubcases10.length = 12 := by
  decide +kernel

#print axioms remainingSubcases10_length

/-- PROVED (choice-free) as an implication: axioms [propext, Quot.sound].
Four case-1/case-0 configurations use the kernel reuse exclusion. The other
twelve configurations use their explicit CNF-unsatisfiability hypotheses. -/
theorem subcase10_excluded_of_remaining_cnf
    (h : ∀ c ∈ remainingSubcases10,
      ¬ ConwayCNF.Satisfiable (cnfZ2b c.1 c.2.1 c.2.2).2)
    (c : Fin 84 × Fin 84 × Fin 84) (hc : c ∈ subcases) (hn : c.1 ≠ cn2) :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ PartnerAt X c.1 ∧ PairAt X c.2.1 c.2.2 := by
  intro ⟨X, hC, hp, hq⟩
  cases he : elementaryCheck c with
  | true => exact subcase_excluded_of_reuse c he ⟨X, hC, hp, hq⟩
  | false =>
    have hr : c ∈ remainingSubcases := by
      apply List.mem_filter.mpr
      exact ⟨hc, by rw [he]; rfl⟩
    have hb : (c.1 == cn2) = false := by
      cases ht : (c.1 == cn2) with
      | false => rfl
      | true => exact False.elim (hn (beq_iff_eq.mp ht))
    have hr10 : c ∈ remainingSubcases10 := by
      apply List.mem_filter.mpr
      exact ⟨hr, by rw [hb]; rfl⟩
    exact h c hr10 (cnfZ2b_sound c.1 c.2.1 c.2.2 X hC hp hq)

#print axioms subcase10_excluded_of_remaining_cnf

/-- PROVED (choice-free) as an implication: axioms [propext, Quot.sound].
The twelve CNF refutations of `remainingSubcases10` leave cases 1 and 0 without a
residual. -/
theorem cases10_empty_of_remaining_cnf
    (h2 : ∀ c ∈ remainingSubcases10,
      ¬ ConwayCNF.Satisfiable (cnfZ2b c.1 c.2.1 c.2.2).2) :
    (¬ ∃ X, FlipConway X ∧ PartnerAt X cn1) ∧ (¬ ∃ X, FlipConway X ∧ PartnerAt X cn0) := by
  refine ⟨fun ⟨X, hC, hp⟩ => ?_, fun ⟨X, hC, hp⟩ => ?_⟩
  · obtain ⟨X', hC', hp', s, hs, hq⟩ :=
      level2 cn1 y1c1 reps1 tab1 l2_check1 hC hp
    apply subcase10_excluded_of_remaining_cnf h2 (cn1, y1c1, s) ?_
      (by change cn1 ≠ cn2; decide +kernel) ⟨X', hC', hp', hq⟩
    unfold subcases
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
  · obtain ⟨X', hC', hp', s, hs, hq⟩ :=
      level2 cn0 y1c0 reps0 tab0 l2_check0 hC hp
    apply subcase10_excluded_of_remaining_cnf h2 (cn0, y1c0, s) ?_
      (by change cn0 ≠ cn2; decide +kernel) ⟨X', hC', hp', hq⟩
    unfold subcases
    exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)

#print axioms cases10_empty_of_remaining_cnf

/-- PROVED (choice-free) as an implication: axioms [propext, Quot.sound].
The global twin split reduces hZ2 to twelve case-1/case-0 CNFs and cnfZ2T.
This is an implication with explicit unsatisfiability premises. -/
theorem noInvolution_of_cnf13
    (h2 : ∀ c ∈ remainingSubcases10,
      ¬ ConwayCNF.Satisfiable (cnfZ2b c.1 c.2.1 c.2.2).2)
    (hT : ¬ ConwayCNF.Satisfiable cnfZ2T.2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  have h10 := cases10_empty_of_remaining_cnf h2
  exact noInvolution_iff_twin_split.mpr
    ⟨h10.1, h10.2, fun ⟨X, hC, hTw⟩ => hT (cnfZ2T_sound X hC hTw)⟩

#print axioms noInvolution_of_cnf13

/-- PROVED (choice-free) as an implication: axioms [propext, Quot.sound].
`Z2NoTwin.noInvolution_iff_case10` removes case 2, so hZ2 follows from the twelve
CNF refutations of `remainingSubcases10` alone; `cnfZ2T` is not needed. -/
theorem noInvolution_of_cnf12
    (h2 : ∀ c ∈ remainingSubcases10,
      ¬ ConwayCNF.Satisfiable (cnfZ2b c.1 c.2.1 c.2.2).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  Z2NoTwin.noInvolution_iff_case10.mpr (cases10_empty_of_remaining_cnf h2)

#print axioms noInvolution_of_cnf12

end Z2Block
end Matrix99
