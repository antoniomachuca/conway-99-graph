/-
  Conway/TestZ2CnfCuts.lean

  Statement pins for the three cut bridges, the clause counts, and a control:
  `cutClauses` alone is satisfiable under the all-false assignment.
-/
import Conway.Z2CnfCuts

namespace Matrix99
namespace TestZ2CnfCuts
open ConwayCNF Z2Block Z2Block.Cuts

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pin_noInvolution_of_cnf12_cut
    (h : ∀ c ∈ remainingSubcases10,
      ¬ Satisfiable (cnfZ2bc c.1 c.2.1 c.2.2).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_cnf12_cut h

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pin_noInvolution_of_cubes12_cut
    (h : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable ((cnfZ2bc c.1 c.2.1 c.2.2).2 ++ units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_cubes12_cut h

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pin_noInvolution_of_cubes_level3_cut
    (h : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeLevel3 c).cubes,
      ¬ Satisfiable ((cnfZ2bc c.1 c.2.1 c.2.2).2 ++ units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_cubes_level3_cut h

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pin_deg3Clauses_length : deg3Clauses.length = 140 :=
  deg3Clauses_length

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pin_s1Clauses_length : s1Clauses.length = 2940 :=
  s1Clauses_length

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pin_cutClauses_sat : Satisfiable cutClauses :=
  cutClauses_sat

#print axioms pin_noInvolution_of_cnf12_cut
#print axioms pin_noInvolution_of_cubes12_cut
#print axioms pin_noInvolution_of_cubes_level3_cut
#print axioms pin_deg3Clauses_length
#print axioms pin_s1Clauses_length
#print axioms pin_cutClauses_sat

end TestZ2CnfCuts
end Matrix99
