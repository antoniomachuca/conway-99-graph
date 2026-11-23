import Conway.Z11Kernel
import Conway.Z11Kernel.E5720
import Conway.Z11Kernel.L5817
import Conway.Z11Kernel.E5818
import Conway.Z11Kernel.E5903

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5719 : rowOpen [2015584] 6 26354 5 13 [5] = true := by
  decide +kernel

theorem step_5719_0 : step 0 [2015584] 6 26354 5 13 5 [5] = some (7, 26354, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_5719_1 : step 1 [2015584] 6 26354 5 13 5 [5] = some (7, 73010, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_5719_2 : step 2 [2015584] 6 26354 5 13 5 [5] = some (7, 119666, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_5719_3 : step 3 [2015584] 6 26354 5 13 5 [5] = some (7, 166322, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_5719_4 : step 4 [2015584] 6 26354 5 13 5 [5] = none := by
  decide +kernel

theorem step_5719_5 : step 5 [2015584] 6 26354 5 13 5 [5] = none := by
  decide +kernel

theorem shape_5719 : search 185 [2015584] 6 26354 5 13 5 9 [5] =
    (((((search 184 [2015584] 7 26354 5 13 5 9 [5] ++ search 184 [2015584] 7 73010 4 12 5 9 [4]) ++ search 184 [2015584] 7 119666 3 9 5 9 [3]) ++ search 184 [2015584] 7 166322 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5719]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5719_0, step_5719_1, step_5719_2, step_5719_3, step_5719_4, step_5719_5]

theorem empty_5719 : search 185 [2015584] 6 26354 5 13 5 9 [5] = [] := by
  rw [shape_5719]
  rw [empty_5720, leaf_5817, empty_5818, empty_5903]
  rfl
