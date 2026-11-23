import Conway.Z11Kernel
import Conway.Z11Kernel.L6896
import Conway.Z11Kernel.L6897
import Conway.Z11Kernel.L6898
import Conway.Z11Kernel.E6899
import Conway.Z11Kernel.L6912

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6895 : rowOpen [2015584, 2307314] 6 15986 8 22 [8, 10] = true := by
  decide +kernel

theorem step_6895_0 : step 0 [2015584, 2307314] 6 15986 8 22 5 [8, 10] = some (7, 15986, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_6895_1 : step 1 [2015584, 2307314] 6 15986 8 22 5 [8, 10] = some (7, 62642, 7, 21, 5, [7, 9]) := by
  decide +kernel

theorem step_6895_2 : step 2 [2015584, 2307314] 6 15986 8 22 5 [8, 10] = some (7, 109298, 6, 18, 5, [6, 8]) := by
  decide +kernel

theorem step_6895_3 : step 3 [2015584, 2307314] 6 15986 8 22 5 [8, 10] = some (7, 155954, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_6895_4 : step 4 [2015584, 2307314] 6 15986 8 22 5 [8, 10] = some (7, 202610, 4, 6, 5, [4, 6]) := by
  decide +kernel

theorem step_6895_5 : step 5 [2015584, 2307314] 6 15986 8 22 5 [8, 10] = none := by
  decide +kernel

theorem shape_6895 : search 177 [2015584, 2307314] 6 15986 8 22 5 9 [8, 10] =
    (((((search 176 [2015584, 2307314] 7 15986 8 22 5 9 [8, 10] ++ search 176 [2015584, 2307314] 7 62642 7 21 5 9 [7, 9]) ++ search 176 [2015584, 2307314] 7 109298 6 18 5 9 [6, 8]) ++ search 176 [2015584, 2307314] 7 155954 5 13 5 9 [5, 7]) ++ search 176 [2015584, 2307314] 7 202610 4 6 5 9 [4, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6895]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6895_0, step_6895_1, step_6895_2, step_6895_3, step_6895_4, step_6895_5]

theorem empty_6895 : search 177 [2015584, 2307314] 6 15986 8 22 5 9 [8, 10] = [] := by
  rw [shape_6895]
  rw [leaf_6896, leaf_6897, leaf_6898, empty_6899, leaf_6912]
  rfl
