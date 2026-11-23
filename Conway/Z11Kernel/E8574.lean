import Conway.Z11Kernel
import Conway.Z11Kernel.L8575
import Conway.Z11Kernel.L8576
import Conway.Z11Kernel.L8577
import Conway.Z11Kernel.L8578
import Conway.Z11Kernel.L8579

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8574 : rowOpen [2015584, 4022354] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_8574_0 : step 0 [2015584, 4022354] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_8574_1 : step 1 [2015584, 4022354] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 14]) := by
  decide +kernel

theorem step_8574_2 : step 2 [2015584, 4022354] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 10]) := by
  decide +kernel

theorem step_8574_3 : step 3 [2015584, 4022354] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 6]) := by
  decide +kernel

theorem step_8574_4 : step 4 [2015584, 4022354] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 2]) := by
  decide +kernel

theorem step_8574_5 : step 5 [2015584, 4022354] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_8574 : search 180 [2015584, 4022354] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 4022354] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 4022354] 4 290 9 23 5 9 [7, 14]) ++ search 179 [2015584, 4022354] 4 506 8 20 5 9 [6, 10]) ++ search 179 [2015584, 4022354] 4 722 7 15 5 9 [5, 6]) ++ search 179 [2015584, 4022354] 4 938 6 8 5 9 [4, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8574]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8574_0, step_8574_1, step_8574_2, step_8574_3, step_8574_4, step_8574_5]

theorem empty_8574 : search 180 [2015584, 4022354] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_8574]
  rw [leaf_8575, leaf_8576, leaf_8577, leaf_8578, leaf_8579]
  rfl
