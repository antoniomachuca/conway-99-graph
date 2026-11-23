import Conway.Z11Kernel
import Conway.Z11Kernel.L6157
import Conway.Z11Kernel.E6158

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6156 : rowOpen [2015584, 5696354] 8 686018 1 1 [1, 3] = true := by
  decide +kernel

theorem step_6156_0 : step 0 [2015584, 5696354] 8 686018 1 1 5 [1, 3] = some (9, 686018, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_6156_1 : step 1 [2015584, 5696354] 8 686018 1 1 5 [1, 3] = some (9, 2365634, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6156_2 : step 2 [2015584, 5696354] 8 686018 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_6156_3 : step 3 [2015584, 5696354] 8 686018 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_6156_4 : step 4 [2015584, 5696354] 8 686018 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_6156_5 : step 5 [2015584, 5696354] 8 686018 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_6156 : search 175 [2015584, 5696354] 8 686018 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5696354] 9 686018 1 1 5 9 [1, 3] ++ search 174 [2015584, 5696354] 9 2365634 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6156]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6156_0, step_6156_1, step_6156_2, step_6156_3, step_6156_4, step_6156_5]

theorem empty_6156 : search 175 [2015584, 5696354] 8 686018 1 1 5 9 [1, 3] = [] := by
  rw [shape_6156]
  rw [leaf_6157, empty_6158]
  rfl
