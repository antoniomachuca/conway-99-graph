import Conway.Z11Kernel
import Conway.Z11Kernel.L6831
import Conway.Z11Kernel.E6832
import Conway.Z11Kernel.E6924

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6830 : rowOpen [2015584] 6 21170 4 6 [4] = true := by
  decide +kernel

theorem step_6830_0 : step 0 [2015584] 6 21170 4 6 5 [4] = some (7, 21170, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_6830_1 : step 1 [2015584] 6 21170 4 6 5 [4] = some (7, 67826, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_6830_2 : step 2 [2015584] 6 21170 4 6 5 [4] = some (7, 114482, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_6830_3 : step 3 [2015584] 6 21170 4 6 5 [4] = none := by
  decide +kernel

theorem step_6830_4 : step 4 [2015584] 6 21170 4 6 5 [4] = none := by
  decide +kernel

theorem step_6830_5 : step 5 [2015584] 6 21170 4 6 5 [4] = none := by
  decide +kernel

theorem shape_6830 : search 185 [2015584] 6 21170 4 6 5 9 [4] =
    (((((search 184 [2015584] 7 21170 4 6 5 9 [4] ++ search 184 [2015584] 7 67826 3 5 5 9 [3]) ++ search 184 [2015584] 7 114482 2 2 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6830]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6830_0, step_6830_1, step_6830_2, step_6830_3, step_6830_4, step_6830_5]

theorem empty_6830 : search 185 [2015584] 6 21170 4 6 5 9 [4] = [] := by
  rw [shape_6830]
  rw [leaf_6831, empty_6832, empty_6924]
  rfl
