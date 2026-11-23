import Conway.Z11Kernel
import Conway.Z11Kernel.L7914
import Conway.Z11Kernel.E7915
import Conway.Z11Kernel.L7933

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7913 : rowOpen [2015584, 3517994] 6 18362 7 21 [7, 7] = true := by
  decide +kernel

theorem step_7913_0 : step 0 [2015584, 3517994] 6 18362 7 21 5 [7, 7] = some (7, 18362, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_7913_1 : step 1 [2015584, 3517994] 6 18362 7 21 5 [7, 7] = some (7, 65018, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_7913_2 : step 2 [2015584, 3517994] 6 18362 7 21 5 [7, 7] = some (7, 111674, 5, 17, 5, [5, 1]) := by
  decide +kernel

theorem step_7913_3 : step 3 [2015584, 3517994] 6 18362 7 21 5 [7, 7] = none := by
  decide +kernel

theorem step_7913_4 : step 4 [2015584, 3517994] 6 18362 7 21 5 [7, 7] = none := by
  decide +kernel

theorem step_7913_5 : step 5 [2015584, 3517994] 6 18362 7 21 5 [7, 7] = none := by
  decide +kernel

theorem shape_7913 : search 177 [2015584, 3517994] 6 18362 7 21 5 9 [7, 7] =
    (((((search 176 [2015584, 3517994] 7 18362 7 21 5 9 [7, 7] ++ search 176 [2015584, 3517994] 7 65018 6 20 5 9 [6, 4]) ++ search 176 [2015584, 3517994] 7 111674 5 17 5 9 [5, 1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7913]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7913_0, step_7913_1, step_7913_2, step_7913_3, step_7913_4, step_7913_5]

theorem empty_7913 : search 177 [2015584, 3517994] 6 18362 7 21 5 9 [7, 7] = [] := by
  rw [shape_7913]
  rw [leaf_7914, empty_7915, leaf_7933]
  rfl
