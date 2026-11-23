import Conway.Z11Kernel
import Conway.Z11Kernel.E6602
import Conway.Z11Kernel.L6653
import Conway.Z11Kernel.E6654

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6601 : rowOpen [2015584] 7 120962 2 4 [2] = true := by
  decide +kernel

theorem step_6601_0 : step 0 [2015584] 7 120962 2 4 5 [2] = some (8, 120962, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6601_1 : step 1 [2015584] 7 120962 2 4 5 [2] = some (8, 400898, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_6601_2 : step 2 [2015584] 7 120962 2 4 5 [2] = some (8, 680834, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6601_3 : step 3 [2015584] 7 120962 2 4 5 [2] = none := by
  decide +kernel

theorem step_6601_4 : step 4 [2015584] 7 120962 2 4 5 [2] = none := by
  decide +kernel

theorem step_6601_5 : step 5 [2015584] 7 120962 2 4 5 [2] = none := by
  decide +kernel

theorem shape_6601 : search 184 [2015584] 7 120962 2 4 5 9 [2] =
    (((((search 183 [2015584] 8 120962 2 4 5 9 [2] ++ search 183 [2015584] 8 400898 1 3 5 9 [1]) ++ search 183 [2015584] 8 680834 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6601]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6601_0, step_6601_1, step_6601_2, step_6601_3, step_6601_4, step_6601_5]

theorem empty_6601 : search 184 [2015584] 7 120962 2 4 5 9 [2] = [] := by
  rw [shape_6601]
  rw [empty_6602, leaf_6653, empty_6654]
  rfl
