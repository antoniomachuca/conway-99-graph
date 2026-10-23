/-
  Conway/Z2CubesLevel3.lean

  Level-3 cube-and-conquer trees for the 12 surviving subcases of
  NoInvolutionOneFixed (hZ2).

  Level 2 (`treeFor` in Conway/Z2Cubes12.lean) fixes the partner orbit of one
  third far vertex y2.  Of its 444 positive leaves, 310 positive leaves timed
  out at 600s and 134 were unattempted when the worker pool was stopped
  (omarchy ~/conway_kit/z2_cubes12/worker_status_pos.json, 2026-10-20).  `tree2`
  (Conway/Z2Cube.lean) splits again on the partner orbit of a fourth far vertex

      y3 = (freeReps (y2 :: Uc c)).headD cy0

  among `freeReps (y3 :: r :: y2 :: Uc c)`, and stops when that partner r is
  the orbit of y3.  Each subcase tree has 1298 leaves.  The twelve trees have
  12 * 1298 = 15576 leaves.

  The last leaf of each tree is the level-2 all-negative cube: every candidate
  partner of y2 is false.  Those twelve CNFs are the cubes already recorded as
  s UNSATISFIABLE and s VERIFIED in proofs/z2_cubes12/.  This file does not
  re-check those DRAT proofs.  The other leaves are PENDING.  hZ2 stays PENDING
  until every leaf CNF has a drat-trim certificate.

  On 2026-10-20, built one target per `lake build`, peak physical footprint:
  Conway.Z2CubesLevel3 913446784 bytes, Conway.TestZ2CubesLevel3 1104026048
  bytes, both under the 2 GiB cap.
  `#print axioms`:
  - treeLevel3_c*_wf: PROVED (choice-free), axioms [propext].
  - treeLevel3_wf: PROVED (choice-free), axioms [propext].
  - noInvolution_of_cubes_level3: PROVED (choice-free) as an implication,
    axioms [propext, Quot.sound].
  - Leaf CNF refutations other than the twelve shared all-negative leaves: PENDING.
-/
import Conway.Z2Cubes12

namespace Matrix99
namespace Z2Block
namespace Cube

open ConwayCNF

/-- An element of `remainingSubcases10`: the triple `(n, y1, s)`. -/
abbrev Subcase : Type := Fin 84 × Fin 84 × Fin 84

/-- Canonical fourth far vertex.  It is the first orbit representative still
free after `Uc c` and `y2For c`. -/
def y3For (c : Subcase) : Fin 84 :=
  (freeReps (y2For c :: Uc c)).headD cy0

/-- Level-3 decision tree for one surviving subcase. -/
def treeLevel3 (c : Subcase) : CubeTree :=
  tree2 (Uc c) (y2For c) (y3For c)

/-! ### Kernel well-formedness, one tree per declaration

Each `treeLevel3_c*_wf`: PROVED (choice-free), axioms [propext]. -/

theorem treeLevel3_c1_s3_wf  : (treeLevel3 c1_s3).wf = true  := by decide +kernel
theorem treeLevel3_c1_s4_wf  : (treeLevel3 c1_s4).wf = true  := by decide +kernel
theorem treeLevel3_c1_s24_wf : (treeLevel3 c1_s24).wf = true := by decide +kernel
theorem treeLevel3_c1_s25_wf : (treeLevel3 c1_s25).wf = true := by decide +kernel
theorem treeLevel3_c1_s26_wf : (treeLevel3 c1_s26).wf = true := by decide +kernel
theorem treeLevel3_c1_s44_wf : (treeLevel3 c1_s44).wf = true := by decide +kernel
theorem treeLevel3_c1_s60_wf : (treeLevel3 c1_s60).wf = true := by decide +kernel

theorem treeLevel3_c0_s2_wf  : (treeLevel3 c0_s2).wf = true  := by decide +kernel
theorem treeLevel3_c0_s6_wf  : (treeLevel3 c0_s6).wf = true  := by decide +kernel
theorem treeLevel3_c0_s45_wf : (treeLevel3 c0_s45).wf = true := by decide +kernel
theorem treeLevel3_c0_s46_wf : (treeLevel3 c0_s46).wf = true := by decide +kernel
theorem treeLevel3_c0_s72_wf : (treeLevel3 c0_s72).wf = true := by decide +kernel

#print axioms treeLevel3_c1_s3_wf
#print axioms treeLevel3_c1_s4_wf
#print axioms treeLevel3_c1_s24_wf
#print axioms treeLevel3_c1_s25_wf
#print axioms treeLevel3_c1_s26_wf
#print axioms treeLevel3_c1_s44_wf
#print axioms treeLevel3_c1_s60_wf
#print axioms treeLevel3_c0_s2_wf
#print axioms treeLevel3_c0_s6_wf
#print axioms treeLevel3_c0_s45_wf
#print axioms treeLevel3_c0_s46_wf
#print axioms treeLevel3_c0_s72_wf

/-- PROVED (choice-free), axioms [propext].
Every level-3 tree on `remainingSubcases10` is well-formed.  The twelve
`decide +kernel` checks stay in separate declarations so the kernel cache does
not hold all twelve trees in one reduction. -/
theorem treeLevel3_wf (c : Subcase) (hc : c ∈ remainingSubcases10) :
    (treeLevel3 c).wf = true := by
  have hlist : remainingSubcases10 =
      [c1_s3, c1_s4, c1_s24, c1_s25, c1_s26, c1_s44, c1_s60,
       c0_s2, c0_s6, c0_s45, c0_s46, c0_s72] := by
    decide +kernel
  rw [hlist] at hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact treeLevel3_c1_s3_wf
  rcases List.mem_cons.mp hc with rfl | hc
  · exact treeLevel3_c1_s4_wf
  rcases List.mem_cons.mp hc with rfl | hc
  · exact treeLevel3_c1_s24_wf
  rcases List.mem_cons.mp hc with rfl | hc
  · exact treeLevel3_c1_s25_wf
  rcases List.mem_cons.mp hc with rfl | hc
  · exact treeLevel3_c1_s26_wf
  rcases List.mem_cons.mp hc with rfl | hc
  · exact treeLevel3_c1_s44_wf
  rcases List.mem_cons.mp hc with rfl | hc
  · exact treeLevel3_c1_s60_wf
  rcases List.mem_cons.mp hc with rfl | hc
  · exact treeLevel3_c0_s2_wf
  rcases List.mem_cons.mp hc with rfl | hc
  · exact treeLevel3_c0_s6_wf
  rcases List.mem_cons.mp hc with rfl | hc
  · exact treeLevel3_c0_s45_wf
  rcases List.mem_cons.mp hc with rfl | hc
  · exact treeLevel3_c0_s46_wf
  rcases List.mem_cons.mp hc with rfl | hc
  · exact treeLevel3_c0_s72_wf
  cases hc

#print axioms treeLevel3_wf

/-! ### Bridge -/

/-- PROVED (choice-free) as an implication, axioms [propext, Quot.sound].  Refuting every level-3 cube of every surviving subcase
gives `NoInvolutionOneFixed`.  The hypothesis `h` is not proved here. -/
theorem noInvolution_of_cubes_level3
    (h : ∀ c ∈ remainingSubcases10, ∀ p ∈ (treeLevel3 c).cubes,
      ¬ ConwayCNF.Satisfiable ((cnfZ2b c.1 c.2.1 c.2.2).2 ++ ConwayCNF.units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  apply noInvolution_of_cnf12
  intro c hc
  exact unsat_of_cubes (cnfZ2b c.1 c.2.1 c.2.2).2 (treeLevel3 c)
    (treeLevel3_wf c hc) (h c hc)

#print axioms noInvolution_of_cubes_level3

end Cube
end Z2Block
end Matrix99
