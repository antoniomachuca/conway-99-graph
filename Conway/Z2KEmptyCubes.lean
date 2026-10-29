/-
  Conway/Z2KEmptyCubes.lean

  The level-2 cube tree on the K = ∅ subcases of the v2 family
  (docs/hz2_paths/32_ktype_v2.md §8).

  Each of the 12 K = ∅ subcase CNFs `cnfKE tailKE c` (c ∈ `remainingSubcases10`) is split by the
  tree `Cube.treeFor c` of Conway/Z2Cubes12.lean: the partner orbit of a third far vertex
  y2 = `y2For c`, 37 positive cubes and one all-negative cube, 456 cubes in all.  The split
  variables are the AND variables `Cube.pv y2 k`, defined by `Cnf.andClauses` inside `baseNP`.

  `cubeUnits c p = typeTail repTab[0] ++ partUnits c ++ units p` is the per-cube units file of
  the exporter (Z2CnfKEmptyCubesTxt.lean), and `kemptyCube_parts` shows that base + v2 tail +
  per-cube units is the cube CNF of the bridge.

  `noInvolution_of_ktype_kempty_cubes`: refutations of the 28 non-empty v2 K-type CNFs and of the
  456 K = ∅ cube CNFs give hZ2.  An implication: none of these CNFs has been refuted, and hZ2
  stays PENDING.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line is a
  subset of [propext, Quot.sound].
-/
import Conway.Z2KTypeV2
import Conway.Z2Cubes12

namespace Matrix99
open ConwayCNF

namespace Z2Block
namespace KEmptyCubes
open KType KEmpty KTypeV2

/-- The per-cube part of a K = ∅ cube CNF: the K = ∅ type tail, the partner units of c and the
    cube units. -/
def cubeUnits (c : Fin 84 × Fin 84 × Fin 84) (p : List Lit) : CNF :=
  typeTail (KType.repTab.getD 0 []) ++ partUnits c ++ units p

/-- The K = ∅ cube CNF is base + v2 tail + per-cube units.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kemptyCube_parts (c : Fin 84 × Fin 84 × Fin 84) (p : List Lit) :
    (cnfKE tailKE c).2 ++ units p = baseNP ++ cutV2 ++ cubeUnits c p := by
  unfold cnfKE tailKE cubeUnits
  simp only [List.append_assoc]

/-- The 12 K = ∅ subcase CNFs from their 456 level-2 cubes.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kempty_of_cubes
    (h : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable ((cnfKE tailKE c).2 ++ units p)) :
    ∀ c ∈ remainingSubcases10, ¬ Satisfiable (cnfKE tailKE c).2 :=
  fun c hc => unsat_of_cubes _ (Cube.treeFor c) (Cube.treeFor_wf c hc) (h c hc)

/-- hZ2 from refutations of the 28 non-empty v2 K-type CNFs `cnfZ2K2 r` (r = 1..28) and of the
    456 K = ∅ cube CNFs `(cnfKE tailKE c).2 ++ units p`, p ∈ `(Cube.treeFor c).cubes`,
    c ∈ `remainingSubcases10`.  An implication: none of these CNFs has been refuted.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_of_ktype_kempty_cubes
    (hK : ∀ r : Fin 29, r.val ≠ 0 → ¬ Satisfiable (cnfZ2K2 r.val).2)
    (hE : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable ((cnfKE tailKE c).2 ++ units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_ktype_cnfs_v2 hK (kempty_of_cubes hE)

/-- The same bridge with each cube CNF written as the exported parts: base, v2 tail, per-cube
    units.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_of_ktype_kempty_cubes_parts
    (hK : ∀ r : Fin 29, r.val ≠ 0 → ¬ Satisfiable (cnfZ2K2 r.val).2)
    (hE : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable (baseNP ++ cutV2 ++ cubeUnits c p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_ktype_kempty_cubes hK fun c hc p hp => by
    rw [kemptyCube_parts]; exact hE c hc p hp

/-- 456 cubes: 38 per subcase.  PROVED (choice-free), axioms [propext]. -/
theorem kempty_cube_count :
    (remainingSubcases10.map fun c => (Cube.treeFor c).cubes.length) =
      [38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38] := by
  decide +kernel

end KEmptyCubes
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.KEmptyCubes.kemptyCube_parts
#print axioms Matrix99.Z2Block.KEmptyCubes.kempty_of_cubes
#print axioms Matrix99.Z2Block.KEmptyCubes.noInvolution_of_ktype_kempty_cubes
#print axioms Matrix99.Z2Block.KEmptyCubes.noInvolution_of_ktype_kempty_cubes_parts
#print axioms Matrix99.Z2Block.KEmptyCubes.kempty_cube_count
