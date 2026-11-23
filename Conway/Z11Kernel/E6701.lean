import Conway.Z11Kernel
import Conway.Z11Kernel.L6702
import Conway.Z11Kernel.L6703
import Conway.Z11Kernel.L6704
import Conway.Z11Kernel.E6705
import Conway.Z11Kernel.L6721

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6701 : rowOpen [2015584, 3979154] 6 23762 7 17 [7, 11] = true := by
  decide +kernel

theorem step_6701_0 : step 0 [2015584, 3979154] 6 23762 7 17 5 [7, 11] = some (7, 23762, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_6701_1 : step 1 [2015584, 3979154] 6 23762 7 17 5 [7, 11] = some (7, 70418, 6, 16, 5, [6, 10]) := by
  decide +kernel

theorem step_6701_2 : step 2 [2015584, 3979154] 6 23762 7 17 5 [7, 11] = some (7, 117074, 5, 13, 5, [5, 9]) := by
  decide +kernel

theorem step_6701_3 : step 3 [2015584, 3979154] 6 23762 7 17 5 [7, 11] = some (7, 163730, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_6701_4 : step 4 [2015584, 3979154] 6 23762 7 17 5 [7, 11] = some (7, 210386, 3, 1, 5, [3, 7]) := by
  decide +kernel

theorem step_6701_5 : step 5 [2015584, 3979154] 6 23762 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_6701 : search 177 [2015584, 3979154] 6 23762 7 17 5 9 [7, 11] =
    (((((search 176 [2015584, 3979154] 7 23762 7 17 5 9 [7, 11] ++ search 176 [2015584, 3979154] 7 70418 6 16 5 9 [6, 10]) ++ search 176 [2015584, 3979154] 7 117074 5 13 5 9 [5, 9]) ++ search 176 [2015584, 3979154] 7 163730 4 8 5 9 [4, 8]) ++ search 176 [2015584, 3979154] 7 210386 3 1 5 9 [3, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6701]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6701_0, step_6701_1, step_6701_2, step_6701_3, step_6701_4, step_6701_5]

theorem empty_6701 : search 177 [2015584, 3979154] 6 23762 7 17 5 9 [7, 11] = [] := by
  rw [shape_6701]
  rw [leaf_6702, leaf_6703, leaf_6704, empty_6705, leaf_6721]
  rfl
