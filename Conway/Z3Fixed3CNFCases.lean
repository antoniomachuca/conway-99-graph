/-
  Conway/Z3Fixed3CNFCases.lean

  hF3 split into 24 CNFs, one per representative configuration of the
  fixed-3 orbit matrix (Conway/Z3Fixed3Cases.lean, Conway/Z3Fixed3Sym.lean).

  * `cnfCase r = cnfFixed3 4 ++ caseUnits r`: the trace-4 CNF plus unit
    clauses fixing the 15 x 15 block (fixed points and the 12 neighbour
    orbits) to the table `Tk r` (same variables as `cnfFixed3 4`).
  * `cnfCase_sound`: a matrix of trace 4 whose block is `Tk r` satisfies it.
  * `conway_no_z3_fixed3_of_cases`: if all 24 CNFs are unsatisfiable, no
    order-3 automorphism with three fixed points exists.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound];
  the unsatisfiability of the 24 CNFs is NOT established here.
-/
import Conway.Z3Fixed3Sym

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z3Fixed3OrbitMatrix
namespace Cnf
open Cases

/-- Unit clauses fixing the 15 x 15 block to the table of configuration `r`. -/
def caseUnits (r : Nat) : CNF :=
  (List.finRange 35).flatMap fun i => (List.finRange 35).flatMap fun j =>
    if i.val < 15 ∧ j.val < 15 then unitsOf i j (Tk r i.val j.val) else []

def cnfCase (r : Nat) : Nat × CNF := ((cnfFixed3 4).1, (cnfFixed3 4).2 ++ caseUnits r)

theorem caseUnits_true (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) (r : Nat)
    (hT : ∀ i j : Fin 35, i.val < 15 → j.val < 15 → M.B i j = Tk r i.val j.val) :
    evalCNF (fullAssign M l) (caseUnits r) = true := by
  unfold caseUnits
  rw [evalCNF_flatMap, List.all_eq_true]
  intro i _
  rw [evalCNF_flatMap, List.all_eq_true]
  intro j _
  show evalCNF _ (if i.val < 15 ∧ j.val < 15 then unitsOf i j (Tk r i.val j.val) else []) = true
  if h : i.val < 15 ∧ j.val < 15 then
    rw [if_pos h]
    exact unitsOf_true M l i j _ (hT i j h.1 h.2)
  else
    rw [if_neg h]
    rfl

theorem cnfCase_sound (M : Z3Fixed3OrbitMatrix) (htr : topologicalTrace35 M.B = 4) (r : Nat)
    (hT : ∀ i j : Fin 35, i.val < 15 → j.val < 15 → M.B i j = Tk r i.val j.val) :
    Satisfiable (cnfCase r).2 :=
  ⟨fullAssign M (allSpecs 4), by
    show evalCNF _ ((cnfFixed3 4).2 ++ caseUnits r) = true
    rw [evalCNF_append, cnfFixed3_eval M 4 htr, caseUnits_true M _ r hT]
    rfl⟩

/-- No fixed-3 orbit matrix of trace 4 once the 24 case CNFs are refuted. -/
theorem no_trace4_of_cases (h : ∀ r, r ∈ reps → ¬ Satisfiable (cnfCase r).2)
    (M : Z3Fixed3OrbitMatrix) (htr : topologicalTrace35 M.B = 4) : False := by
  obtain ⟨M', htr', r, hr, hT⟩ := exists_rep_table M htr
  exact h r hr (cnfCase_sound M' htr' r hT)

end Cnf
end Z3Fixed3OrbitMatrix

/-- Graph level: refuting the 24 case CNFs excludes every order-3 automorphism with three
    fixed points. -/
theorem conway_no_z3_fixed3_of_cases
    (h : ∀ r, r ∈ Z3Fixed3OrbitMatrix.Cases.reps →
      ¬ ConwayCNF.Satisfiable (Z3Fixed3OrbitMatrix.Cnf.cnfCase r).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧
      ∃ (g : Fin 99 → Fin 99),
        (Function.CBijective g) ∧
        (g^[3] = id) ∧
        (∃ (f1 f2 f3 : Fin 99), f1 ≠ f2 ∧ f2 ≠ f3 ∧ f1 ≠ f3 ∧
          g f1 = f1 ∧ g f2 = f2 ∧ g f3 = f3 ∧
          (∀ i, g i = i → i = f1 ∨ i = f2 ∨ i = f3)) ∧
        (∀ i j, A (g i) (g j) = A i j) := by
  rintro ⟨A, hA, g, _hb, h3, ⟨f1, f2, f3, h12, h23, h13, hf1, hf2, hf3, hfix⟩, hiso⟩
  exact Z3Fixed3OrbitMatrix.Cnf.no_trace4_of_cases h _
    (Z3Fixed3Mod3.induced_trace_four A hA g h3 hiso f1 f2 f3 h12 h23 h13 hf1 hf2 hf3 hfix)

#print axioms Z3Fixed3OrbitMatrix.Cnf.cnfCase_sound
#print axioms Z3Fixed3OrbitMatrix.Cnf.no_trace4_of_cases
#print axioms conway_no_z3_fixed3_of_cases

end Matrix99
