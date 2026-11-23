import Conway.Z11Kernel
import Conway.Z11Kernel.L510
import Conway.Z11Kernel.E511

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_509 : rowOpen [112014] 6 16035 4 10 [2] = true := by
  decide +kernel

theorem step_509_0 : step 0 [112014] 6 16035 4 10 5 [2] = some (7, 16035, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_509_1 : step 1 [112014] 6 16035 4 10 5 [2] = some (7, 62691, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_509_2 : step 2 [112014] 6 16035 4 10 5 [2] = none := by
  decide +kernel

theorem step_509_3 : step 3 [112014] 6 16035 4 10 5 [2] = none := by
  decide +kernel

theorem step_509_4 : step 4 [112014] 6 16035 4 10 5 [2] = none := by
  decide +kernel

theorem step_509_5 : step 5 [112014] 6 16035 4 10 5 [2] = none := by
  decide +kernel

theorem shape_509 : search 185 [112014] 6 16035 4 10 5 9 [2] =
    (((((search 184 [112014] 7 16035 4 10 5 9 [2] ++ search 184 [112014] 7 62691 3 9 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_509]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_509_0, step_509_1, step_509_2, step_509_3, step_509_4, step_509_5]

theorem empty_509 : search 185 [112014] 6 16035 4 10 5 9 [2] = [] := by
  rw [shape_509]
  rw [leaf_510, empty_511]
  rfl
