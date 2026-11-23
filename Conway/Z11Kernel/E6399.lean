import Conway.Z11Kernel
import Conway.Z11Kernel.L6400
import Conway.Z11Kernel.L6401
import Conway.Z11Kernel.E6402
import Conway.Z11Kernel.L6414

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6399 : rowOpen [2015584, 5152034] 6 17282 7 21 [7, 7] = true := by
  decide +kernel

theorem step_6399_0 : step 0 [2015584, 5152034] 6 17282 7 21 5 [7, 7] = some (7, 17282, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_6399_1 : step 1 [2015584, 5152034] 6 17282 7 21 5 [7, 7] = some (7, 63938, 6, 20, 5, [6, 5]) := by
  decide +kernel

theorem step_6399_2 : step 2 [2015584, 5152034] 6 17282 7 21 5 [7, 7] = some (7, 110594, 5, 17, 5, [5, 3]) := by
  decide +kernel

theorem step_6399_3 : step 3 [2015584, 5152034] 6 17282 7 21 5 [7, 7] = some (7, 157250, 4, 12, 5, [4, 1]) := by
  decide +kernel

theorem step_6399_4 : step 4 [2015584, 5152034] 6 17282 7 21 5 [7, 7] = none := by
  decide +kernel

theorem step_6399_5 : step 5 [2015584, 5152034] 6 17282 7 21 5 [7, 7] = none := by
  decide +kernel

theorem shape_6399 : search 177 [2015584, 5152034] 6 17282 7 21 5 9 [7, 7] =
    (((((search 176 [2015584, 5152034] 7 17282 7 21 5 9 [7, 7] ++ search 176 [2015584, 5152034] 7 63938 6 20 5 9 [6, 5]) ++ search 176 [2015584, 5152034] 7 110594 5 17 5 9 [5, 3]) ++ search 176 [2015584, 5152034] 7 157250 4 12 5 9 [4, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6399]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6399_0, step_6399_1, step_6399_2, step_6399_3, step_6399_4, step_6399_5]

theorem empty_6399 : search 177 [2015584, 5152034] 6 17282 7 21 5 9 [7, 7] = [] := by
  rw [shape_6399]
  rw [leaf_6400, leaf_6401, empty_6402, leaf_6414]
  rfl
