/-
  Conway/TestZ2CubesLevel3.lean

  Kernel audit of the level-3 cube trees in Conway/Z2CubesLevel3.lean.
  Each `decide +kernel` is its own declaration.  A single reduction over all
  twelve trees is not used.

  `#print axioms noInvolution_of_cubes_level3` must stay inside
  [propext, Quot.sound].  There is no `sorry`.
-/
import Conway.Z2CubesLevel3

namespace Matrix99
namespace Z2Block
namespace Cube

/-! ### Orbit anchors.  The Python exporter checks these same numbers. -/

theorem test_y2_c1_s3 : (y2For c1_s3).val = 4 := by decide +kernel
theorem test_y3_c1_s3 : (y3For c1_s3).val = 5 := by decide +kernel
theorem test_pv_c1_s3 : pv (y2For c1_s3) (y3For c1_s3) = 36714 := by decide +kernel

theorem test_y2_c0_s72 : (y2For c0_s72).val = 2 := by decide +kernel
theorem test_y3_c0_s72 : (y3For c0_s72).val = 3 := by decide +kernel
theorem test_pv_c0_s72 : pv (y2For c0_s72) (y3For c0_s72) = 22432 := by decide +kernel

/-- First leaf of `Z2_c1_s3`: the partner of y2 is y3, so the cube is the single
positive literal `pv(y2, y3)`. -/
theorem test_cube0_lit_c1_s3 :
    ((treeLevel3 c1_s3).cubes.headD []).headD 0 = (36714 : Int) := by
  decide +kernel

theorem test_cube0_len_c1_s3 :
    ((treeLevel3 c1_s3).cubes.headD []).length = 1 := by
  decide +kernel

/-- Last leaf of `Z2_c1_s3`: every candidate partner of y2 is false.
The first literal is `-pv(y2, y3)`. -/
theorem test_cube_last_lit_c1_s3 :
    ((treeLevel3 c1_s3).cubes.getLastD []).headD 0 = (-36714 : Int) := by
  decide +kernel

#print axioms test_y2_c1_s3
#print axioms test_y3_c1_s3
#print axioms test_pv_c1_s3
#print axioms test_y2_c0_s72
#print axioms test_y3_c0_s72
#print axioms test_pv_c0_s72
#print axioms test_cube0_lit_c1_s3
#print axioms test_cube0_len_c1_s3
#print axioms test_cube_last_lit_c1_s3

/-! ### One size check per tree. -/

theorem test_size_c1_s3  : (treeLevel3 c1_s3).size = 1298 := by decide +kernel
theorem test_size_c1_s4  : (treeLevel3 c1_s4).size = 1298 := by decide +kernel
theorem test_size_c1_s24 : (treeLevel3 c1_s24).size = 1298 := by decide +kernel
theorem test_size_c1_s25 : (treeLevel3 c1_s25).size = 1298 := by decide +kernel
theorem test_size_c1_s26 : (treeLevel3 c1_s26).size = 1298 := by decide +kernel
theorem test_size_c1_s44 : (treeLevel3 c1_s44).size = 1298 := by decide +kernel
theorem test_size_c1_s60 : (treeLevel3 c1_s60).size = 1298 := by decide +kernel

theorem test_size_c0_s2  : (treeLevel3 c0_s2).size = 1298 := by decide +kernel
theorem test_size_c0_s6  : (treeLevel3 c0_s6).size = 1298 := by decide +kernel
theorem test_size_c0_s45 : (treeLevel3 c0_s45).size = 1298 := by decide +kernel
theorem test_size_c0_s46 : (treeLevel3 c0_s46).size = 1298 := by decide +kernel
theorem test_size_c0_s72 : (treeLevel3 c0_s72).size = 1298 := by decide +kernel

#print axioms test_size_c1_s3
#print axioms test_size_c1_s4
#print axioms test_size_c1_s24
#print axioms test_size_c1_s25
#print axioms test_size_c1_s26
#print axioms test_size_c1_s44
#print axioms test_size_c1_s60
#print axioms test_size_c0_s2
#print axioms test_size_c0_s6
#print axioms test_size_c0_s45
#print axioms test_size_c0_s46
#print axioms test_size_c0_s72

/-- 12 trees times 1298 leaves.  This arithmetic check does not recompute the trees.
The twelve `test_size_*` theorems are the kernel count. -/
theorem test_level3_cube_arithmetic : 12 * 1298 = 15576 := by decide +kernel

#print axioms test_level3_cube_arithmetic

/-! ### Axiom audit of the bridge. -/

#print axioms noInvolution_of_cubes_level3
#print axioms treeLevel3_wf

end Cube
end Z2Block
end Matrix99
