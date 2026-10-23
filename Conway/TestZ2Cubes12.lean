/-
  Conway/TestZ2Cubes12.lean

  Kernel verification tests for the 12 Cube-and-Conquer decision trees in Conway.Z2Cubes12.
  Verifies:
  - Exact subcase list matching remainingSubcases10 (length = 12)
  - Well-formedness of all 12 trees in the Lean kernel
  - Each decision tree has size = 38 (37 candidate partner leaves + 1 all-negative leaf)
  - Total cubes count across all 12 subcases = 456
  - Axioms strictly a subset of [propext, Quot.sound] (choice-free)
-/
import Conway.Z2Cubes12

namespace Matrix99
namespace Z2Block
namespace Cube

/-! ### Subcase Length and Explicit Enumeration Tests -/

/-- PROVED (choice-free): remainingSubcases10 has length 12. -/
theorem test_remainingSubcases10_len : remainingSubcases10.length = 12 := by
  decide +kernel

#print axioms test_remainingSubcases10_len

/-- PROVED (choice-free): remainingSubcases10 matches the 12 explicit canonical subcases. -/
theorem test_subcases_explicit :
    remainingSubcases10 =
      [c1_s3, c1_s4, c1_s24, c1_s25, c1_s26, c1_s44, c1_s60,
       c0_s2, c0_s6, c0_s45, c0_s46, c0_s72] := by
  decide +kernel

#print axioms test_subcases_explicit

/-! ### Well-Formedness Kernel Checks -/

/-- PROVED (choice-free): All 12 decision trees are simultaneously well-formed. -/
theorem test_all_trees_wf :
    remainingSubcases10.all (fun c => (treeFor c).wf) = true := by
  decide +kernel

#print axioms test_all_trees_wf

/-! ### Tree Size and Total Cube Count Kernel Checks -/

/-- PROVED (choice-free): Each of the 12 trees produces exactly 38 cubes. -/
theorem test_each_tree_size :
    (remainingSubcases10.map fun c => (treeFor c).size) =
      [38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38] := by
  decide +kernel

#print axioms test_each_tree_size

/-- PROVED (choice-free): Total number of cubes across the 12 subcases is exactly 456. -/
theorem test_total_cubes_count :
    ((remainingSubcases10.map fun c => (treeFor c).size).foldl (· + ·) 0) = 456 := by
  decide +kernel

#print axioms test_total_cubes_count

/-! ### Individual Tree Size Tests -/

theorem test_tree_c1_s3_size  : tree_c1_s3.size  = 38 := by decide +kernel
theorem test_tree_c1_s4_size  : tree_c1_s4.size  = 38 := by decide +kernel
theorem test_tree_c1_s24_size : tree_c1_s24.size = 38 := by decide +kernel
theorem test_tree_c1_s25_size : tree_c1_s25.size = 38 := by decide +kernel
theorem test_tree_c1_s26_size : tree_c1_s26.size = 38 := by decide +kernel
theorem test_tree_c1_s44_size : tree_c1_s44.size = 38 := by decide +kernel
theorem test_tree_c1_s60_size : tree_c1_s60.size = 38 := by decide +kernel

theorem test_tree_c0_s2_size  : tree_c0_s2.size  = 38 := by decide +kernel
theorem test_tree_c0_s6_size  : tree_c0_s6.size  = 38 := by decide +kernel
theorem test_tree_c0_s45_size : tree_c0_s45.size = 38 := by decide +kernel
theorem test_tree_c0_s46_size : tree_c0_s46.size = 38 := by decide +kernel
theorem test_tree_c0_s72_size : tree_c0_s72.size = 38 := by decide +kernel

#print axioms test_tree_c1_s3_size
#print axioms test_tree_c1_s4_size
#print axioms test_tree_c1_s24_size
#print axioms test_tree_c1_s25_size
#print axioms test_tree_c1_s26_size
#print axioms test_tree_c1_s44_size
#print axioms test_tree_c1_s60_size
#print axioms test_tree_c0_s2_size
#print axioms test_tree_c0_s6_size
#print axioms test_tree_c0_s45_size
#print axioms test_tree_c0_s46_size
#print axioms test_tree_c0_s72_size

end Cube
end Z2Block
end Matrix99
