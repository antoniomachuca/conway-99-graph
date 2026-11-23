import Conway.Z11Kernel
import Conway.Z11Kernel.L3216
import Conway.Z11Kernel.L3217
import Conway.Z11Kernel.E3218
import Conway.Z11Kernel.L3231
import Conway.Z11Kernel.L3232

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3215 : rowOpen [2015584, 7343354] 5 3242 7 17 [7, 11] = true := by
  decide +kernel

theorem step_3215_0 : step 0 [2015584, 7343354] 5 3242 7 17 5 [7, 11] = some (6, 3242, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_3215_1 : step 1 [2015584, 7343354] 5 3242 7 17 5 [7, 11] = some (6, 11018, 6, 16, 5, [6, 9]) := by
  decide +kernel

theorem step_3215_2 : step 2 [2015584, 7343354] 5 3242 7 17 5 [7, 11] = some (6, 18794, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_3215_3 : step 3 [2015584, 7343354] 5 3242 7 17 5 [7, 11] = some (6, 26570, 4, 8, 5, [4, 5]) := by
  decide +kernel

theorem step_3215_4 : step 4 [2015584, 7343354] 5 3242 7 17 5 [7, 11] = some (6, 34346, 3, 1, 5, [3, 3]) := by
  decide +kernel

theorem step_3215_5 : step 5 [2015584, 7343354] 5 3242 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_3215 : search 178 [2015584, 7343354] 5 3242 7 17 5 9 [7, 11] =
    (((((search 177 [2015584, 7343354] 6 3242 7 17 5 9 [7, 11] ++ search 177 [2015584, 7343354] 6 11018 6 16 5 9 [6, 9]) ++ search 177 [2015584, 7343354] 6 18794 5 13 5 9 [5, 7]) ++ search 177 [2015584, 7343354] 6 26570 4 8 5 9 [4, 5]) ++ search 177 [2015584, 7343354] 6 34346 3 1 5 9 [3, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3215]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3215_0, step_3215_1, step_3215_2, step_3215_3, step_3215_4, step_3215_5]

theorem empty_3215 : search 178 [2015584, 7343354] 5 3242 7 17 5 9 [7, 11] = [] := by
  rw [shape_3215]
  rw [leaf_3216, leaf_3217, empty_3218, leaf_3231, leaf_3232]
  rfl
