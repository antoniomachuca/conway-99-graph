import Conway.Z11Kernel
import Conway.Z11Kernel.L6179
import Conway.Z11Kernel.L6180
import Conway.Z11Kernel.E6181

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6178 : rowOpen [2015584] 8 937442 2 4 [2] = true := by
  decide +kernel

theorem step_6178_0 : step 0 [2015584] 8 937442 2 4 5 [2] = some (9, 937442, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6178_1 : step 1 [2015584] 8 937442 2 4 5 [2] = some (9, 2617058, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_6178_2 : step 2 [2015584] 8 937442 2 4 5 [2] = some (9, 4296674, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6178_3 : step 3 [2015584] 8 937442 2 4 5 [2] = none := by
  decide +kernel

theorem step_6178_4 : step 4 [2015584] 8 937442 2 4 5 [2] = none := by
  decide +kernel

theorem step_6178_5 : step 5 [2015584] 8 937442 2 4 5 [2] = none := by
  decide +kernel

theorem shape_6178 : search 183 [2015584] 8 937442 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 937442 2 4 5 9 [2] ++ search 182 [2015584] 9 2617058 1 3 5 9 [1]) ++ search 182 [2015584] 9 4296674 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6178]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6178_0, step_6178_1, step_6178_2, step_6178_3, step_6178_4, step_6178_5]

theorem empty_6178 : search 183 [2015584] 8 937442 2 4 5 9 [2] = [] := by
  rw [shape_6178]
  rw [leaf_6179, leaf_6180, empty_6181]
  rfl
