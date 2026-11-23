import Conway.Z11Kernel
import Conway.Z11Kernel.L6151
import Conway.Z11Kernel.L6152
import Conway.Z11Kernel.E6153
import Conway.Z11Kernel.L6163

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6150 : rowOpen [2015584, 5696354] 6 32834 5 9 [5, 11] = true := by
  decide +kernel

theorem step_6150_0 : step 0 [2015584, 5696354] 6 32834 5 9 5 [5, 11] = some (7, 32834, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_6150_1 : step 1 [2015584, 5696354] 6 32834 5 9 5 [5, 11] = some (7, 79490, 4, 8, 5, [4, 9]) := by
  decide +kernel

theorem step_6150_2 : step 2 [2015584, 5696354] 6 32834 5 9 5 [5, 11] = some (7, 126146, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_6150_3 : step 3 [2015584, 5696354] 6 32834 5 9 5 [5, 11] = some (7, 172802, 2, 0, 5, [2, 5]) := by
  decide +kernel

theorem step_6150_4 : step 4 [2015584, 5696354] 6 32834 5 9 5 [5, 11] = none := by
  decide +kernel

theorem step_6150_5 : step 5 [2015584, 5696354] 6 32834 5 9 5 [5, 11] = none := by
  decide +kernel

theorem shape_6150 : search 177 [2015584, 5696354] 6 32834 5 9 5 9 [5, 11] =
    (((((search 176 [2015584, 5696354] 7 32834 5 9 5 9 [5, 11] ++ search 176 [2015584, 5696354] 7 79490 4 8 5 9 [4, 9]) ++ search 176 [2015584, 5696354] 7 126146 3 5 5 9 [3, 7]) ++ search 176 [2015584, 5696354] 7 172802 2 0 5 9 [2, 5]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6150]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6150_0, step_6150_1, step_6150_2, step_6150_3, step_6150_4, step_6150_5]

theorem empty_6150 : search 177 [2015584, 5696354] 6 32834 5 9 5 9 [5, 11] = [] := by
  rw [shape_6150]
  rw [leaf_6151, leaf_6152, empty_6153, leaf_6163]
  rfl
