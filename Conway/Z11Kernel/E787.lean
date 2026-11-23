import Conway.Z11Kernel
import Conway.Z11Kernel.L788
import Conway.Z11Kernel.L789
import Conway.Z11Kernel.L790
import Conway.Z11Kernel.L791

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_787 : rowOpen [337734] 6 10599 5 13 [5] = true := by
  decide +kernel

theorem step_787_0 : step 0 [337734] 6 10599 5 13 5 [5] = some (7, 10599, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_787_1 : step 1 [337734] 6 10599 5 13 5 [5] = some (7, 57255, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_787_2 : step 2 [337734] 6 10599 5 13 5 [5] = some (7, 103911, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_787_3 : step 3 [337734] 6 10599 5 13 5 [5] = some (7, 150567, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_787_4 : step 4 [337734] 6 10599 5 13 5 [5] = none := by
  decide +kernel

theorem step_787_5 : step 5 [337734] 6 10599 5 13 5 [5] = none := by
  decide +kernel

theorem shape_787 : search 185 [337734] 6 10599 5 13 5 9 [5] =
    (((((search 184 [337734] 7 10599 5 13 5 9 [5] ++ search 184 [337734] 7 57255 4 12 5 9 [4]) ++ search 184 [337734] 7 103911 3 9 5 9 [3]) ++ search 184 [337734] 7 150567 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_787]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_787_0, step_787_1, step_787_2, step_787_3, step_787_4, step_787_5]

theorem empty_787 : search 185 [337734] 6 10599 5 13 5 9 [5] = [] := by
  rw [shape_787]
  rw [leaf_788, leaf_789, leaf_790, leaf_791]
  rfl
