import Conway.Z11Kernel
import Conway.Z11Kernel.L6132
import Conway.Z11Kernel.L6133
import Conway.Z11Kernel.E6134
import Conway.Z11Kernel.E6178

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6131 : rowOpen [2015584] 7 97634 5 13 [5] = true := by
  decide +kernel

theorem step_6131_0 : step 0 [2015584] 7 97634 5 13 5 [5] = some (8, 97634, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_6131_1 : step 1 [2015584] 7 97634 5 13 5 [5] = some (8, 377570, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_6131_2 : step 2 [2015584] 7 97634 5 13 5 [5] = some (8, 657506, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_6131_3 : step 3 [2015584] 7 97634 5 13 5 [5] = some (8, 937442, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6131_4 : step 4 [2015584] 7 97634 5 13 5 [5] = none := by
  decide +kernel

theorem step_6131_5 : step 5 [2015584] 7 97634 5 13 5 [5] = none := by
  decide +kernel

theorem shape_6131 : search 184 [2015584] 7 97634 5 13 5 9 [5] =
    (((((search 183 [2015584] 8 97634 5 13 5 9 [5] ++ search 183 [2015584] 8 377570 4 12 5 9 [4]) ++ search 183 [2015584] 8 657506 3 9 5 9 [3]) ++ search 183 [2015584] 8 937442 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6131]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6131_0, step_6131_1, step_6131_2, step_6131_3, step_6131_4, step_6131_5]

theorem empty_6131 : search 184 [2015584] 7 97634 5 13 5 9 [5] = [] := by
  rw [shape_6131]
  rw [leaf_6132, leaf_6133, empty_6134, empty_6178]
  rfl
