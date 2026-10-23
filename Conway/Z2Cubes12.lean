/-
  Conway/Z2Cubes12.lean

  Cube-and-conquer decision trees and sound bridge reduction for the 12 surviving
  level-2 subcases of hypothesis NoInvolutionOneFixed (hZ2) in Conway's 99-graph problem.

  Each monolithic subcase formula c ∈ remainingSubcases10 is split on the partner
  orbit candidates of a 3rd far vertex y2 = (freeReps (Uc c)).headD cy0.
  There are 37 candidate partner orbits (elements of freeReps (y2 :: Uc c)) plus 1
  all-negative leaf, yielding 38 cubes per subcase and 12 × 38 = 456 cubes total.

  Status:
  - individual tree wf theorems: PROVED (choice-free), axioms [propext].
  - treeFor_wf: PROVED (choice-free), axioms [propext, Quot.sound].
  - noInvolution_of_cubes12: PROVED (choice-free) as an implication, axioms [propext, Quot.sound].
  - individual subcase bridges z2_*_of_cubes: PROVED (choice-free) as implications,
    axioms [propext, Quot.sound].
  - Cube CNF refutations: the 12 all-negative leaves (cube 37) are PROVED at CNF scope
    (CaDiCaL s UNSATISFIABLE, drat-trim s VERIFIED; proofs/z2_cubes12/).  The other 444
    remain PENDING.
-/
import Conway.Z2TwinBridge
import Conway.Z2Cube

namespace Matrix99
namespace Z2Block
namespace Cube

open ConwayCNF

/-- The list of distinguished vertices for a second-level subcase tuple c = (n, y1, s). -/
def Uc (c : Fin 84 × Fin 84 × Fin 84) : List (Fin 84) := [cy0, c.1, c.2.1, c.2.2]

/-- The canonical choice of 3rd far vertex y2 for subcase c. -/
def y2For (c : Fin 84 × Fin 84 × Fin 84) : Fin 84 := (freeReps (Uc c)).headD cy0

/-- The 38-cube decision tree for subcase c, branching over free partner candidate orbits. -/
def treeFor (c : Fin 84 × Fin 84 × Fin 84) : CubeTree := tree1 (Uc c) (y2For c)

/-! ### Individual Subcase Definitions and Trees -/

def c1_s3  : Fin 84 × Fin 84 × Fin 84 := (cn1, y1c1, ⟨3, by decide⟩)
def c1_s4  : Fin 84 × Fin 84 × Fin 84 := (cn1, y1c1, ⟨4, by decide⟩)
def c1_s24 : Fin 84 × Fin 84 × Fin 84 := (cn1, y1c1, ⟨24, by decide⟩)
def c1_s25 : Fin 84 × Fin 84 × Fin 84 := (cn1, y1c1, ⟨25, by decide⟩)
def c1_s26 : Fin 84 × Fin 84 × Fin 84 := (cn1, y1c1, ⟨26, by decide⟩)
def c1_s44 : Fin 84 × Fin 84 × Fin 84 := (cn1, y1c1, ⟨44, by decide⟩)
def c1_s60 : Fin 84 × Fin 84 × Fin 84 := (cn1, y1c1, ⟨60, by decide⟩)

def c0_s2  : Fin 84 × Fin 84 × Fin 84 := (cn0, y1c0, ⟨2, by decide⟩)
def c0_s6  : Fin 84 × Fin 84 × Fin 84 := (cn0, y1c0, ⟨6, by decide⟩)
def c0_s45 : Fin 84 × Fin 84 × Fin 84 := (cn0, y1c0, ⟨45, by decide⟩)
def c0_s46 : Fin 84 × Fin 84 × Fin 84 := (cn0, y1c0, ⟨46, by decide⟩)
def c0_s72 : Fin 84 × Fin 84 × Fin 84 := (cn0, y1c0, ⟨72, by decide⟩)

def tree_c1_s3  : CubeTree := treeFor c1_s3
def tree_c1_s4  : CubeTree := treeFor c1_s4
def tree_c1_s24 : CubeTree := treeFor c1_s24
def tree_c1_s25 : CubeTree := treeFor c1_s25
def tree_c1_s26 : CubeTree := treeFor c1_s26
def tree_c1_s44 : CubeTree := treeFor c1_s44
def tree_c1_s60 : CubeTree := treeFor c1_s60

def tree_c0_s2  : CubeTree := treeFor c0_s2
def tree_c0_s6  : CubeTree := treeFor c0_s6
def tree_c0_s45 : CubeTree := treeFor c0_s45
def tree_c0_s46 : CubeTree := treeFor c0_s46
def tree_c0_s72 : CubeTree := treeFor c0_s72

/-! ### Kernel Proofs of Well-Formedness -/

/-- PROVED (choice-free): axioms [propext]. -/
theorem tree_c1_s3_wf  : tree_c1_s3.wf = true  := by decide +kernel
theorem tree_c1_s4_wf  : tree_c1_s4.wf = true  := by decide +kernel
theorem tree_c1_s24_wf : tree_c1_s24.wf = true := by decide +kernel
theorem tree_c1_s25_wf : tree_c1_s25.wf = true := by decide +kernel
theorem tree_c1_s26_wf : tree_c1_s26.wf = true := by decide +kernel
theorem tree_c1_s44_wf : tree_c1_s44.wf = true := by decide +kernel
theorem tree_c1_s60_wf : tree_c1_s60.wf = true := by decide +kernel

theorem tree_c0_s2_wf  : tree_c0_s2.wf = true  := by decide +kernel
theorem tree_c0_s6_wf  : tree_c0_s6.wf = true  := by decide +kernel
theorem tree_c0_s45_wf : tree_c0_s45.wf = true := by decide +kernel
theorem tree_c0_s46_wf : tree_c0_s46.wf = true := by decide +kernel
theorem tree_c0_s72_wf : tree_c0_s72.wf = true := by decide +kernel

#print axioms tree_c1_s3_wf
#print axioms tree_c1_s4_wf
#print axioms tree_c1_s24_wf
#print axioms tree_c1_s25_wf
#print axioms tree_c1_s26_wf
#print axioms tree_c1_s44_wf
#print axioms tree_c1_s60_wf
#print axioms tree_c0_s2_wf
#print axioms tree_c0_s6_wf
#print axioms tree_c0_s45_wf
#print axioms tree_c0_s46_wf
#print axioms tree_c0_s72_wf

/-- PROVED (choice-free): axioms [propext, Quot.sound]. All 12 decision trees are well-formed. -/
theorem treeFor_wf (c : Fin 84 × Fin 84 × Fin 84) (hc : c ∈ remainingSubcases10) :
    (treeFor c).wf = true := by
  have hall : remainingSubcases10.all (fun c => (treeFor c).wf) = true := by
    decide +kernel
  exact all_of_mem (p := fun c => (treeFor c).wf) hall hc

#print axioms treeFor_wf

/-! ### Grand Bridge Theorem -/

/-- PROVED (choice-free) as an implication: axioms [propext, Quot.sound].
Grand bridge reducing hZ2 to the unsatisfiability of the 12 × 38 = 456 cube CNFs. -/
theorem noInvolution_of_cubes12
    (h : ∀ c ∈ remainingSubcases10, ∀ p ∈ (treeFor c).cubes,
      ¬ ConwayCNF.Satisfiable ((cnfZ2b c.1 c.2.1 c.2.2).2 ++ ConwayCNF.units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  apply noInvolution_of_cnf12
  intro c hc
  exact unsat_of_cubes (cnfZ2b c.1 c.2.1 c.2.2).2 (treeFor c) (treeFor_wf c hc) (h c hc)

#print axioms noInvolution_of_cubes12

/-! ### Individual Subcase Bridge Theorems -/

theorem z2_c1_s3_of_cubes
    (h : ∀ p ∈ tree_c1_s3.cubes, ¬ Satisfiable ((cnfZ2b c1_s3.1 c1_s3.2.1 c1_s3.2.2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b c1_s3.1 c1_s3.2.1 c1_s3.2.2).2 :=
  unsat_of_cubes _ tree_c1_s3 tree_c1_s3_wf h

theorem z2_c1_s4_of_cubes
    (h : ∀ p ∈ tree_c1_s4.cubes, ¬ Satisfiable ((cnfZ2b c1_s4.1 c1_s4.2.1 c1_s4.2.2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b c1_s4.1 c1_s4.2.1 c1_s4.2.2).2 :=
  unsat_of_cubes _ tree_c1_s4 tree_c1_s4_wf h

theorem z2_c1_s24_of_cubes
    (h : ∀ p ∈ tree_c1_s24.cubes, ¬ Satisfiable ((cnfZ2b c1_s24.1 c1_s24.2.1 c1_s24.2.2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b c1_s24.1 c1_s24.2.1 c1_s24.2.2).2 :=
  unsat_of_cubes _ tree_c1_s24 tree_c1_s24_wf h

theorem z2_c1_s25_of_cubes
    (h : ∀ p ∈ tree_c1_s25.cubes, ¬ Satisfiable ((cnfZ2b c1_s25.1 c1_s25.2.1 c1_s25.2.2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b c1_s25.1 c1_s25.2.1 c1_s25.2.2).2 :=
  unsat_of_cubes _ tree_c1_s25 tree_c1_s25_wf h

theorem z2_c1_s26_of_cubes
    (h : ∀ p ∈ tree_c1_s26.cubes, ¬ Satisfiable ((cnfZ2b c1_s26.1 c1_s26.2.1 c1_s26.2.2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b c1_s26.1 c1_s26.2.1 c1_s26.2.2).2 :=
  unsat_of_cubes _ tree_c1_s26 tree_c1_s26_wf h

theorem z2_c1_s44_of_cubes
    (h : ∀ p ∈ tree_c1_s44.cubes, ¬ Satisfiable ((cnfZ2b c1_s44.1 c1_s44.2.1 c1_s44.2.2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b c1_s44.1 c1_s44.2.1 c1_s44.2.2).2 :=
  unsat_of_cubes _ tree_c1_s44 tree_c1_s44_wf h

theorem z2_c1_s60_of_cubes
    (h : ∀ p ∈ tree_c1_s60.cubes, ¬ Satisfiable ((cnfZ2b c1_s60.1 c1_s60.2.1 c1_s60.2.2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b c1_s60.1 c1_s60.2.1 c1_s60.2.2).2 :=
  unsat_of_cubes _ tree_c1_s60 tree_c1_s60_wf h

theorem z2_c0_s2_of_cubes
    (h : ∀ p ∈ tree_c0_s2.cubes, ¬ Satisfiable ((cnfZ2b c0_s2.1 c0_s2.2.1 c0_s2.2.2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b c0_s2.1 c0_s2.2.1 c0_s2.2.2).2 :=
  unsat_of_cubes _ tree_c0_s2 tree_c0_s2_wf h

theorem z2_c0_s6_of_cubes
    (h : ∀ p ∈ tree_c0_s6.cubes, ¬ Satisfiable ((cnfZ2b c0_s6.1 c0_s6.2.1 c0_s6.2.2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b c0_s6.1 c0_s6.2.1 c0_s6.2.2).2 :=
  unsat_of_cubes _ tree_c0_s6 tree_c0_s6_wf h

theorem z2_c0_s45_of_cubes
    (h : ∀ p ∈ tree_c0_s45.cubes, ¬ Satisfiable ((cnfZ2b c0_s45.1 c0_s45.2.1 c0_s45.2.2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b c0_s45.1 c0_s45.2.1 c0_s45.2.2).2 :=
  unsat_of_cubes _ tree_c0_s45 tree_c0_s45_wf h

theorem z2_c0_s46_of_cubes
    (h : ∀ p ∈ tree_c0_s46.cubes, ¬ Satisfiable ((cnfZ2b c0_s46.1 c0_s46.2.1 c0_s46.2.2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b c0_s46.1 c0_s46.2.1 c0_s46.2.2).2 :=
  unsat_of_cubes _ tree_c0_s46 tree_c0_s46_wf h

theorem z2_c0_s72_of_cubes
    (h : ∀ p ∈ tree_c0_s72.cubes, ¬ Satisfiable ((cnfZ2b c0_s72.1 c0_s72.2.1 c0_s72.2.2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b c0_s72.1 c0_s72.2.1 c0_s72.2.2).2 :=
  unsat_of_cubes _ tree_c0_s72 tree_c0_s72_wf h

#print axioms z2_c1_s3_of_cubes
#print axioms z2_c1_s4_of_cubes
#print axioms z2_c1_s24_of_cubes
#print axioms z2_c1_s25_of_cubes
#print axioms z2_c1_s26_of_cubes
#print axioms z2_c1_s44_of_cubes
#print axioms z2_c1_s60_of_cubes
#print axioms z2_c0_s2_of_cubes
#print axioms z2_c0_s6_of_cubes
#print axioms z2_c0_s45_of_cubes
#print axioms z2_c0_s46_of_cubes
#print axioms z2_c0_s72_of_cubes

end Cube
end Z2Block
end Matrix99
