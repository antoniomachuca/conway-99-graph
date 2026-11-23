import Conway.Z11Kernel
import Conway.Z11Kernel.L7964
import Conway.Z11Kernel.E7965
import Conway.Z11Kernel.L7978

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7963 : rowOpen [2015584, 718634] 6 18362 7 21 [7, 7] = true := by
  decide +kernel

theorem step_7963_0 : step 0 [2015584, 718634] 6 18362 7 21 5 [7, 7] = some (7, 18362, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_7963_1 : step 1 [2015584, 718634] 6 18362 7 21 5 [7, 7] = some (7, 65018, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_7963_2 : step 2 [2015584, 718634] 6 18362 7 21 5 [7, 7] = some (7, 111674, 5, 17, 5, [5, 1]) := by
  decide +kernel

theorem step_7963_3 : step 3 [2015584, 718634] 6 18362 7 21 5 [7, 7] = none := by
  decide +kernel

theorem step_7963_4 : step 4 [2015584, 718634] 6 18362 7 21 5 [7, 7] = none := by
  decide +kernel

theorem step_7963_5 : step 5 [2015584, 718634] 6 18362 7 21 5 [7, 7] = none := by
  decide +kernel

theorem shape_7963 : search 177 [2015584, 718634] 6 18362 7 21 5 9 [7, 7] =
    (((((search 176 [2015584, 718634] 7 18362 7 21 5 9 [7, 7] ++ search 176 [2015584, 718634] 7 65018 6 20 5 9 [6, 4]) ++ search 176 [2015584, 718634] 7 111674 5 17 5 9 [5, 1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7963]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7963_0, step_7963_1, step_7963_2, step_7963_3, step_7963_4, step_7963_5]

theorem empty_7963 : search 177 [2015584, 718634] 6 18362 7 21 5 9 [7, 7] = [] := by
  rw [shape_7963]
  rw [leaf_7964, empty_7965, leaf_7978]
  rfl
