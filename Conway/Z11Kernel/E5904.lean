import Conway.Z11Kernel
import Conway.Z11Kernel.L5905
import Conway.Z11Kernel.L5906
import Conway.Z11Kernel.E5907

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5904 : rowOpen [2015584] 8 166322 2 4 [2] = true := by
  decide +kernel

theorem step_5904_0 : step 0 [2015584] 8 166322 2 4 5 [2] = some (9, 166322, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_5904_1 : step 1 [2015584] 8 166322 2 4 5 [2] = some (9, 1845938, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_5904_2 : step 2 [2015584] 8 166322 2 4 5 [2] = some (9, 3525554, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5904_3 : step 3 [2015584] 8 166322 2 4 5 [2] = none := by
  decide +kernel

theorem step_5904_4 : step 4 [2015584] 8 166322 2 4 5 [2] = none := by
  decide +kernel

theorem step_5904_5 : step 5 [2015584] 8 166322 2 4 5 [2] = none := by
  decide +kernel

theorem shape_5904 : search 183 [2015584] 8 166322 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 166322 2 4 5 9 [2] ++ search 182 [2015584] 9 1845938 1 3 5 9 [1]) ++ search 182 [2015584] 9 3525554 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5904]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5904_0, step_5904_1, step_5904_2, step_5904_3, step_5904_4, step_5904_5]

theorem empty_5904 : search 183 [2015584] 8 166322 2 4 5 9 [2] = [] := by
  rw [shape_5904]
  rw [leaf_5905, leaf_5906, empty_5907]
  rfl
