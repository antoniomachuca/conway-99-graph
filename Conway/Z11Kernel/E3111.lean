import Conway.Z11Kernel
import Conway.Z11Kernel.L3112
import Conway.Z11Kernel.L3113
import Conway.Z11Kernel.L3114
import Conway.Z11Kernel.E3115
import Conway.Z11Kernel.L3133

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3111 : rowOpen [2015584, 4582874] 5 3242 7 17 [7, 11] = true := by
  decide +kernel

theorem step_3111_0 : step 0 [2015584, 4582874] 5 3242 7 17 5 [7, 11] = some (6, 3242, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_3111_1 : step 1 [2015584, 4582874] 5 3242 7 17 5 [7, 11] = some (6, 11018, 6, 16, 5, [6, 10]) := by
  decide +kernel

theorem step_3111_2 : step 2 [2015584, 4582874] 5 3242 7 17 5 [7, 11] = some (6, 18794, 5, 13, 5, [5, 9]) := by
  decide +kernel

theorem step_3111_3 : step 3 [2015584, 4582874] 5 3242 7 17 5 [7, 11] = some (6, 26570, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_3111_4 : step 4 [2015584, 4582874] 5 3242 7 17 5 [7, 11] = some (6, 34346, 3, 1, 5, [3, 7]) := by
  decide +kernel

theorem step_3111_5 : step 5 [2015584, 4582874] 5 3242 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_3111 : search 178 [2015584, 4582874] 5 3242 7 17 5 9 [7, 11] =
    (((((search 177 [2015584, 4582874] 6 3242 7 17 5 9 [7, 11] ++ search 177 [2015584, 4582874] 6 11018 6 16 5 9 [6, 10]) ++ search 177 [2015584, 4582874] 6 18794 5 13 5 9 [5, 9]) ++ search 177 [2015584, 4582874] 6 26570 4 8 5 9 [4, 8]) ++ search 177 [2015584, 4582874] 6 34346 3 1 5 9 [3, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3111]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3111_0, step_3111_1, step_3111_2, step_3111_3, step_3111_4, step_3111_5]

theorem empty_3111 : search 178 [2015584, 4582874] 5 3242 7 17 5 9 [7, 11] = [] := by
  rw [shape_3111]
  rw [leaf_3112, leaf_3113, leaf_3114, empty_3115, leaf_3133]
  rfl
