import Conway.Z11Kernel
import Conway.Z11Kernel.L5786
import Conway.Z11Kernel.E5787
import Conway.Z11Kernel.L5801

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5785 : rowOpen [2015584, 4225394] 7 197426 3 5 [3, 7] = true := by
  decide +kernel

theorem step_5785_0 : step 0 [2015584, 4225394] 7 197426 3 5 5 [3, 7] = some (8, 197426, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_5785_1 : step 1 [2015584, 4225394] 7 197426 3 5 5 [3, 7] = some (8, 477362, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_5785_2 : step 2 [2015584, 4225394] 7 197426 3 5 5 [3, 7] = some (8, 757298, 1, 1, 5, [1, 1]) := by
  decide +kernel

theorem step_5785_3 : step 3 [2015584, 4225394] 7 197426 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_5785_4 : step 4 [2015584, 4225394] 7 197426 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_5785_5 : step 5 [2015584, 4225394] 7 197426 3 5 5 [3, 7] = none := by
  decide +kernel

theorem shape_5785 : search 176 [2015584, 4225394] 7 197426 3 5 5 9 [3, 7] =
    (((((search 175 [2015584, 4225394] 8 197426 3 5 5 9 [3, 7] ++ search 175 [2015584, 4225394] 8 477362 2 4 5 9 [2, 4]) ++ search 175 [2015584, 4225394] 8 757298 1 1 5 9 [1, 1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5785]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5785_0, step_5785_1, step_5785_2, step_5785_3, step_5785_4, step_5785_5]

theorem empty_5785 : search 176 [2015584, 4225394] 7 197426 3 5 5 9 [3, 7] = [] := by
  rw [shape_5785]
  rw [leaf_5786, empty_5787, leaf_5801]
  rfl
