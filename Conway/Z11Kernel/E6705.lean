import Conway.Z11Kernel
import Conway.Z11Kernel.L6706
import Conway.Z11Kernel.L6707
import Conway.Z11Kernel.E6708

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6705 : rowOpen [2015584, 3979154] 7 163730 4 8 [4, 8] = true := by
  decide +kernel

theorem step_6705_0 : step 0 [2015584, 3979154] 7 163730 4 8 5 [4, 8] = some (8, 163730, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_6705_1 : step 1 [2015584, 3979154] 7 163730 4 8 5 [4, 8] = some (8, 443666, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_6705_2 : step 2 [2015584, 3979154] 7 163730 4 8 5 [4, 8] = some (8, 723602, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6705_3 : step 3 [2015584, 3979154] 7 163730 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_6705_4 : step 4 [2015584, 3979154] 7 163730 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_6705_5 : step 5 [2015584, 3979154] 7 163730 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_6705 : search 176 [2015584, 3979154] 7 163730 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 3979154] 8 163730 4 8 5 9 [4, 8] ++ search 175 [2015584, 3979154] 8 443666 3 7 5 9 [3, 6]) ++ search 175 [2015584, 3979154] 8 723602 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6705]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6705_0, step_6705_1, step_6705_2, step_6705_3, step_6705_4, step_6705_5]

theorem empty_6705 : search 176 [2015584, 3979154] 7 163730 4 8 5 9 [4, 8] = [] := by
  rw [shape_6705]
  rw [leaf_6706, leaf_6707, empty_6708]
  rfl
