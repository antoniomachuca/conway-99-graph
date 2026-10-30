/-
  Conway/Z2KTypeCubes.lean

  Cube trees for the v2 K-type CNFs `cnfZ2K2 r`, r = 1..7 (docs/hz2_paths/34_ktype_cubes.md).
  These CNFs fix no partner orbit, so the split is the full free list:

    ya = cy0
    yb = head of freeReps [cy0]
    ktTree1 = tree1 [] ya     -- partner orbit of ya
    ktTree2 = tree2 [] ya yb  -- partner of ya, then partner of yb

  The trees do not depend on r.  `#eval` gives `ktTree1.cubes.length = 42` and
  `ktTree2.cubes.length = 1602`.

  `noInvolution_of_ktype_cubes_mixed`: hZ2 from, for each r = 1..28, a refutation of v1, or of
  v2, or of every level-1 cube of v2, or of every level-2 cube of v2, together with the 456
  K = ∅ cubes.  An implication.  No cube CNF is refuted here, and hZ2 stays PENDING.

  Status: PROVED (choice-free) where the `#print axioms` line is a subset of
  [propext, Quot.sound].  The two `wf` theorems are [propext] when `decide +kernel` is the
  only kernel step.
-/
import Conway.Z2KTypeMix

namespace Matrix99
open ConwayCNF

namespace Z2Block
namespace KTypeCubes
open KType KTypeV2 KEmpty KEmptyCubes KTypeMix Cube

/-- Far vertex whose partner orbit is the first split. -/
def ya : Fin 84 := cy0

/-- Far vertex whose partner orbit is the second split. -/
def yb : Fin 84 := (freeReps [cy0]).headD cy0

/-- Level-1 split: one cube per free partner orbit of `ya`, plus the all-negative cube. -/
def ktTree1 : CubeTree := tree1 [] ya

/-- Level-2 split: partner of `ya`, then partner of `yb`. -/
def ktTree2 : CubeTree := tree2 [] ya yb

/-- PROVED (choice-free), axioms [propext]. -/
theorem ktTree1_wf : ktTree1.wf = true := by decide +kernel

/-- PROVED (choice-free), axioms [propext]. -/
theorem ktTree2_wf : ktTree2.wf = true := by decide +kernel

#eval ktTree1.cubes.length
#eval ktTree2.cubes.length

/-- Refuting every level-1 cube refutes `cnfZ2K2 r`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cnfZ2K2_of_cubes1 (r : Nat)
    (h : ∀ p ∈ ktTree1.cubes, ¬ Satisfiable ((cnfZ2K2 r).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2K2 r).2 :=
  unsat_of_cubes _ ktTree1 ktTree1_wf h

/-- Refuting every level-2 cube refutes `cnfZ2K2 r`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cnfZ2K2_of_cubes2 (r : Nat)
    (h : ∀ p ∈ ktTree2.cubes, ¬ Satisfiable ((cnfZ2K2 r).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2K2 r).2 :=
  unsat_of_cubes _ ktTree2 ktTree2_wf h

/-- The exported cube CNF is base + v2 tail + (type tail ++ cube units).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ktCube_parts (r : Nat) (p : List Lit) :
    (cnfZ2K2 r).2 ++ units p =
      baseNP ++ cutV2 ++ (typeTail (KType.repTab.getD r []) ++ units p) := by
  unfold cnfZ2K2
  simp only [List.append_assoc]

/-- hZ2 from, for each r = 1..28, a refutation of v1 or of v2 or of every level-1 cube of
    `cnfZ2K2 r` or of every level-2 cube, and from the 456 K = ∅ cubes.  An implication.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_of_ktype_cubes_mixed
    (hK : ∀ r : Fin 29, r.val ≠ 0 →
      ¬ Satisfiable (cnfZ2K r.val).2 ∨
      ¬ Satisfiable (cnfZ2K2 r.val).2 ∨
      (∀ p ∈ ktTree1.cubes, ¬ Satisfiable ((cnfZ2K2 r.val).2 ++ units p)) ∨
      (∀ p ∈ ktTree2.cubes, ¬ Satisfiable ((cnfZ2K2 r.val).2 ++ units p)))
    (hE : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable ((cnfKE tailKE c).2 ++ units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_ktype_kempty_cubes (fun r hr =>
    (hK r hr).elim (unsat_v2_of_v1 r.val) fun h2 =>
      h2.elim id fun h3 =>
        h3.elim (cnfZ2K2_of_cubes1 r.val) (cnfZ2K2_of_cubes2 r.val)) hE

end KTypeCubes
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.KTypeCubes.ktTree1_wf
#print axioms Matrix99.Z2Block.KTypeCubes.ktTree2_wf
#print axioms Matrix99.Z2Block.KTypeCubes.cnfZ2K2_of_cubes1
#print axioms Matrix99.Z2Block.KTypeCubes.cnfZ2K2_of_cubes2
#print axioms Matrix99.Z2Block.KTypeCubes.ktCube_parts
#print axioms Matrix99.Z2Block.KTypeCubes.noInvolution_of_ktype_cubes_mixed
