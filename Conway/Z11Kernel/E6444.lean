import Conway.Z11Kernel
import Conway.Z11Kernel.L6445
import Conway.Z11Kernel.L6446
import Conway.Z11Kernel.E6447
import Conway.Z11Kernel.L6459

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6444 : rowOpen [2015584, 952994] 6 17282 7 21 [7, 7] = true := by
  decide +kernel

theorem step_6444_0 : step 0 [2015584, 952994] 6 17282 7 21 5 [7, 7] = some (7, 17282, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_6444_1 : step 1 [2015584, 952994] 6 17282 7 21 5 [7, 7] = some (7, 63938, 6, 20, 5, [6, 5]) := by
  decide +kernel

theorem step_6444_2 : step 2 [2015584, 952994] 6 17282 7 21 5 [7, 7] = some (7, 110594, 5, 17, 5, [5, 3]) := by
  decide +kernel

theorem step_6444_3 : step 3 [2015584, 952994] 6 17282 7 21 5 [7, 7] = some (7, 157250, 4, 12, 5, [4, 1]) := by
  decide +kernel

theorem step_6444_4 : step 4 [2015584, 952994] 6 17282 7 21 5 [7, 7] = none := by
  decide +kernel

theorem step_6444_5 : step 5 [2015584, 952994] 6 17282 7 21 5 [7, 7] = none := by
  decide +kernel

theorem shape_6444 : search 177 [2015584, 952994] 6 17282 7 21 5 9 [7, 7] =
    (((((search 176 [2015584, 952994] 7 17282 7 21 5 9 [7, 7] ++ search 176 [2015584, 952994] 7 63938 6 20 5 9 [6, 5]) ++ search 176 [2015584, 952994] 7 110594 5 17 5 9 [5, 3]) ++ search 176 [2015584, 952994] 7 157250 4 12 5 9 [4, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6444]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6444_0, step_6444_1, step_6444_2, step_6444_3, step_6444_4, step_6444_5]

theorem empty_6444 : search 177 [2015584, 952994] 6 17282 7 21 5 9 [7, 7] = [] := by
  rw [shape_6444]
  rw [leaf_6445, leaf_6446, empty_6447, leaf_6459]
  rfl
