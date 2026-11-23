import Conway.Z11Kernel
import Conway.Z11Kernel.L6346
import Conway.Z11Kernel.L6347
import Conway.Z11Kernel.L6348
import Conway.Z11Kernel.L6349
import Conway.Z11Kernel.E6350

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6345 : rowOpen [2015584, 4218914] 6 17282 7 21 [7, 7] = true := by
  decide +kernel

theorem step_6345_0 : step 0 [2015584, 4218914] 6 17282 7 21 5 [7, 7] = some (7, 17282, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_6345_1 : step 1 [2015584, 4218914] 6 17282 7 21 5 [7, 7] = some (7, 63938, 6, 20, 5, [6, 7]) := by
  decide +kernel

theorem step_6345_2 : step 2 [2015584, 4218914] 6 17282 7 21 5 [7, 7] = some (7, 110594, 5, 17, 5, [5, 7]) := by
  decide +kernel

theorem step_6345_3 : step 3 [2015584, 4218914] 6 17282 7 21 5 [7, 7] = some (7, 157250, 4, 12, 5, [4, 7]) := by
  decide +kernel

theorem step_6345_4 : step 4 [2015584, 4218914] 6 17282 7 21 5 [7, 7] = some (7, 203906, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_6345_5 : step 5 [2015584, 4218914] 6 17282 7 21 5 [7, 7] = none := by
  decide +kernel

theorem shape_6345 : search 177 [2015584, 4218914] 6 17282 7 21 5 9 [7, 7] =
    (((((search 176 [2015584, 4218914] 7 17282 7 21 5 9 [7, 7] ++ search 176 [2015584, 4218914] 7 63938 6 20 5 9 [6, 7]) ++ search 176 [2015584, 4218914] 7 110594 5 17 5 9 [5, 7]) ++ search 176 [2015584, 4218914] 7 157250 4 12 5 9 [4, 7]) ++ search 176 [2015584, 4218914] 7 203906 3 5 5 9 [3, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6345]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6345_0, step_6345_1, step_6345_2, step_6345_3, step_6345_4, step_6345_5]

theorem empty_6345 : search 177 [2015584, 4218914] 6 17282 7 21 5 9 [7, 7] = [] := by
  rw [shape_6345]
  rw [leaf_6346, leaf_6347, leaf_6348, leaf_6349, empty_6350]
  rfl
