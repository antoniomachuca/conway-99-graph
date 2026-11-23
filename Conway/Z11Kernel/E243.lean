import Conway.Z11Kernel
import Conway.Z11Kernel.L244
import Conway.Z11Kernel.E245

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_243 : rowOpen [112014] 6 11271 3 3 [2] = true := by
  decide +kernel

theorem step_243_0 : step 0 [112014] 6 11271 3 3 5 [2] = some (7, 11271, 3, 3, 5, [2]) := by
  decide +kernel

theorem step_243_1 : step 1 [112014] 6 11271 3 3 5 [2] = some (7, 57927, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_243_2 : step 2 [112014] 6 11271 3 3 5 [2] = none := by
  decide +kernel

theorem step_243_3 : step 3 [112014] 6 11271 3 3 5 [2] = none := by
  decide +kernel

theorem step_243_4 : step 4 [112014] 6 11271 3 3 5 [2] = none := by
  decide +kernel

theorem step_243_5 : step 5 [112014] 6 11271 3 3 5 [2] = none := by
  decide +kernel

theorem shape_243 : search 185 [112014] 6 11271 3 3 5 9 [2] =
    (((((search 184 [112014] 7 11271 3 3 5 9 [2] ++ search 184 [112014] 7 57927 2 2 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_243]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_243_0, step_243_1, step_243_2, step_243_3, step_243_4, step_243_5]

theorem empty_243 : search 185 [112014] 6 11271 3 3 5 9 [2] = [] := by
  rw [shape_243]
  rw [leaf_244, empty_245]
  rfl
