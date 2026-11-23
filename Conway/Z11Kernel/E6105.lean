import Conway.Z11Kernel
import Conway.Z11Kernel.L6106
import Conway.Z11Kernel.L6107
import Conway.Z11Kernel.L6108
import Conway.Z11Kernel.E6109

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6105 : rowOpen [2015584, 2086994] 8 936146 3 9 [3, 3] = true := by
  decide +kernel

theorem step_6105_0 : step 0 [2015584, 2086994] 8 936146 3 9 5 [3, 3] = some (9, 936146, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_6105_1 : step 1 [2015584, 2086994] 8 936146 3 9 5 [3, 3] = some (9, 2615762, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_6105_2 : step 2 [2015584, 2086994] 8 936146 3 9 5 [3, 3] = some (9, 4295378, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_6105_3 : step 3 [2015584, 2086994] 8 936146 3 9 5 [3, 3] = some (9, 5974994, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6105_4 : step 4 [2015584, 2086994] 8 936146 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_6105_5 : step 5 [2015584, 2086994] 8 936146 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_6105 : search 175 [2015584, 2086994] 8 936146 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2086994] 9 936146 3 9 5 9 [3, 3] ++ search 174 [2015584, 2086994] 9 2615762 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2086994] 9 4295378 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2086994] 9 5974994 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6105]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6105_0, step_6105_1, step_6105_2, step_6105_3, step_6105_4, step_6105_5]

theorem empty_6105 : search 175 [2015584, 2086994] 8 936146 3 9 5 9 [3, 3] = [] := by
  rw [shape_6105]
  rw [leaf_6106, leaf_6107, leaf_6108, empty_6109]
  rfl
