import Conway.Z11Kernel
import Conway.Z11Kernel.L531
import Conway.Z11Kernel.L532
import Conway.Z11Kernel.E533

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_530 : rowOpen [112014] 6 1779 5 13 [4] = true := by
  decide +kernel

theorem step_530_0 : step 0 [112014] 6 1779 5 13 5 [4] = some (7, 1779, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_530_1 : step 1 [112014] 6 1779 5 13 5 [4] = some (7, 48435, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_530_2 : step 2 [112014] 6 1779 5 13 5 [4] = some (7, 95091, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_530_3 : step 3 [112014] 6 1779 5 13 5 [4] = none := by
  decide +kernel

theorem step_530_4 : step 4 [112014] 6 1779 5 13 5 [4] = none := by
  decide +kernel

theorem step_530_5 : step 5 [112014] 6 1779 5 13 5 [4] = none := by
  decide +kernel

theorem shape_530 : search 185 [112014] 6 1779 5 13 5 9 [4] =
    (((((search 184 [112014] 7 1779 5 13 5 9 [4] ++ search 184 [112014] 7 48435 4 12 5 9 [2]) ++ search 184 [112014] 7 95091 3 9 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_530]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_530_0, step_530_1, step_530_2, step_530_3, step_530_4, step_530_5]

theorem empty_530 : search 185 [112014] 6 1779 5 13 5 9 [4] = [] := by
  rw [shape_530]
  rw [leaf_531, leaf_532, empty_533]
  rfl
