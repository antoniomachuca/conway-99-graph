import Conway.Z11Kernel
import Conway.Z11Kernel.L196
import Conway.Z11Kernel.L197
import Conway.Z11Kernel.L198
import Conway.Z11Kernel.E199

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_195 : rowOpen [112014] 6 9759 5 13 [6] = true := by
  decide +kernel

theorem step_195_0 : step 0 [112014] 6 9759 5 13 5 [6] = some (7, 9759, 5, 13, 5, [6]) := by
  decide +kernel

theorem step_195_1 : step 1 [112014] 6 9759 5 13 5 [6] = some (7, 56415, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_195_2 : step 2 [112014] 6 9759 5 13 5 [6] = some (7, 103071, 3, 9, 5, [2]) := by
  decide +kernel

theorem step_195_3 : step 3 [112014] 6 9759 5 13 5 [6] = some (7, 149727, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_195_4 : step 4 [112014] 6 9759 5 13 5 [6] = none := by
  decide +kernel

theorem step_195_5 : step 5 [112014] 6 9759 5 13 5 [6] = none := by
  decide +kernel

theorem shape_195 : search 185 [112014] 6 9759 5 13 5 9 [6] =
    (((((search 184 [112014] 7 9759 5 13 5 9 [6] ++ search 184 [112014] 7 56415 4 12 5 9 [4]) ++ search 184 [112014] 7 103071 3 9 5 9 [2]) ++ search 184 [112014] 7 149727 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_195]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_195_0, step_195_1, step_195_2, step_195_3, step_195_4, step_195_5]

theorem empty_195 : search 185 [112014] 6 9759 5 13 5 9 [6] = [] := by
  rw [shape_195]
  rw [leaf_196, leaf_197, leaf_198, empty_199]
  rfl
