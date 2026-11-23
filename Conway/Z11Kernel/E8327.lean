import Conway.Z11Kernel
import Conway.Z11Kernel.L8328
import Conway.Z11Kernel.E8329
import Conway.Z11Kernel.L8352
import Conway.Z11Kernel.L8353

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8327 : rowOpen [2015584, 2111834] 6 24842 7 19 [7, 9] = true := by
  decide +kernel

theorem step_8327_0 : step 0 [2015584, 2111834] 6 24842 7 19 5 [7, 9] = some (7, 24842, 7, 19, 5, [7, 9]) := by
  decide +kernel

theorem step_8327_1 : step 1 [2015584, 2111834] 6 24842 7 19 5 [7, 9] = some (7, 71498, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_8327_2 : step 2 [2015584, 2111834] 6 24842 7 19 5 [7, 9] = some (7, 118154, 5, 15, 5, [5, 3]) := by
  decide +kernel

theorem step_8327_3 : step 3 [2015584, 2111834] 6 24842 7 19 5 [7, 9] = some (7, 164810, 4, 10, 5, [4, 0]) := by
  decide +kernel

theorem step_8327_4 : step 4 [2015584, 2111834] 6 24842 7 19 5 [7, 9] = none := by
  decide +kernel

theorem step_8327_5 : step 5 [2015584, 2111834] 6 24842 7 19 5 [7, 9] = none := by
  decide +kernel

theorem shape_8327 : search 177 [2015584, 2111834] 6 24842 7 19 5 9 [7, 9] =
    (((((search 176 [2015584, 2111834] 7 24842 7 19 5 9 [7, 9] ++ search 176 [2015584, 2111834] 7 71498 6 18 5 9 [6, 6]) ++ search 176 [2015584, 2111834] 7 118154 5 15 5 9 [5, 3]) ++ search 176 [2015584, 2111834] 7 164810 4 10 5 9 [4, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8327]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8327_0, step_8327_1, step_8327_2, step_8327_3, step_8327_4, step_8327_5]

theorem empty_8327 : search 177 [2015584, 2111834] 6 24842 7 19 5 9 [7, 9] = [] := by
  rw [shape_8327]
  rw [leaf_8328, empty_8329, leaf_8352, leaf_8353]
  rfl
