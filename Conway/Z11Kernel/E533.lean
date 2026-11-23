import Conway.Z11Kernel
import Conway.Z11Kernel.E534
import Conway.Z11Kernel.L543
import Conway.Z11Kernel.L544
import Conway.Z11Kernel.L545

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_533 : rowOpen [112014] 7 95091 3 9 [0] = true := by
  decide +kernel

theorem step_533_0 : step 0 [112014] 7 95091 3 9 5 [0] = some (8, 95091, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_533_1 : step 1 [112014] 7 95091 3 9 5 [0] = some (8, 375027, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_533_2 : step 2 [112014] 7 95091 3 9 5 [0] = some (8, 654963, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_533_3 : step 3 [112014] 7 95091 3 9 5 [0] = some (8, 934899, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_533_4 : step 4 [112014] 7 95091 3 9 5 [0] = none := by
  decide +kernel

theorem step_533_5 : step 5 [112014] 7 95091 3 9 5 [0] = none := by
  decide +kernel

theorem shape_533 : search 184 [112014] 7 95091 3 9 5 9 [0] =
    (((((search 183 [112014] 8 95091 3 9 5 9 [0] ++ search 183 [112014] 8 375027 2 8 5 9 [0]) ++ search 183 [112014] 8 654963 1 5 5 9 [0]) ++ search 183 [112014] 8 934899 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_533]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_533_0, step_533_1, step_533_2, step_533_3, step_533_4, step_533_5]

theorem empty_533 : search 184 [112014] 7 95091 3 9 5 9 [0] = [] := by
  rw [shape_533]
  rw [empty_534, leaf_543, leaf_544, leaf_545]
  rfl
