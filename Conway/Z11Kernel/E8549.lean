import Conway.Z11Kernel
import Conway.Z11Kernel.L8550
import Conway.Z11Kernel.E8551
import Conway.Z11Kernel.E8582
import Conway.Z11Kernel.L8650

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8549 : rowOpen [2015584] 5 2162 7 13 [7] = true := by
  decide +kernel

theorem step_8549_0 : step 0 [2015584] 5 2162 7 13 5 [7] = some (6, 2162, 7, 13, 5, [7]) := by
  decide +kernel

theorem step_8549_1 : step 1 [2015584] 5 2162 7 13 5 [7] = some (6, 9938, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_8549_2 : step 2 [2015584] 5 2162 7 13 5 [7] = some (6, 17714, 5, 9, 5, [5]) := by
  decide +kernel

theorem step_8549_3 : step 3 [2015584] 5 2162 7 13 5 [7] = some (6, 25490, 4, 4, 5, [4]) := by
  decide +kernel

theorem step_8549_4 : step 4 [2015584] 5 2162 7 13 5 [7] = none := by
  decide +kernel

theorem step_8549_5 : step 5 [2015584] 5 2162 7 13 5 [7] = none := by
  decide +kernel

theorem shape_8549 : search 186 [2015584] 5 2162 7 13 5 9 [7] =
    (((((search 185 [2015584] 6 2162 7 13 5 9 [7] ++ search 185 [2015584] 6 9938 6 12 5 9 [6]) ++ search 185 [2015584] 6 17714 5 9 5 9 [5]) ++ search 185 [2015584] 6 25490 4 4 5 9 [4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8549]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8549_0, step_8549_1, step_8549_2, step_8549_3, step_8549_4, step_8549_5]

theorem empty_8549 : search 186 [2015584] 5 2162 7 13 5 9 [7] = [] := by
  rw [shape_8549]
  rw [leaf_8550, empty_8551, empty_8582, leaf_8650]
  rfl
