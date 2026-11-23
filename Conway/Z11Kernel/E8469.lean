import Conway.Z11Kernel
import Conway.Z11Kernel.L8470
import Conway.Z11Kernel.L8471
import Conway.Z11Kernel.L8472
import Conway.Z11Kernel.L8473
import Conway.Z11Kernel.L8474

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8469 : rowOpen [2015584, 3472634] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_8469_0 : step 0 [2015584, 3472634] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_8469_1 : step 1 [2015584, 3472634] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 15]) := by
  decide +kernel

theorem step_8469_2 : step 2 [2015584, 3472634] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 12]) := by
  decide +kernel

theorem step_8469_3 : step 3 [2015584, 3472634] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 9]) := by
  decide +kernel

theorem step_8469_4 : step 4 [2015584, 3472634] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 6]) := by
  decide +kernel

theorem step_8469_5 : step 5 [2015584, 3472634] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_8469 : search 180 [2015584, 3472634] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 3472634] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 3472634] 4 290 9 23 5 9 [7, 15]) ++ search 179 [2015584, 3472634] 4 506 8 20 5 9 [6, 12]) ++ search 179 [2015584, 3472634] 4 722 7 15 5 9 [5, 9]) ++ search 179 [2015584, 3472634] 4 938 6 8 5 9 [4, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8469]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8469_0, step_8469_1, step_8469_2, step_8469_3, step_8469_4, step_8469_5]

theorem empty_8469 : search 180 [2015584, 3472634] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_8469]
  rw [leaf_8470, leaf_8471, leaf_8472, leaf_8473, leaf_8474]
  rfl
