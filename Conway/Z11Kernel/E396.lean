import Conway.Z11Kernel
import Conway.Z11Kernel.E397
import Conway.Z11Kernel.L404
import Conway.Z11Kernel.E405

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_396 : rowOpen [112014] 5 3939 5 9 [4] = true := by
  decide +kernel

theorem step_396_0 : step 0 [112014] 5 3939 5 9 5 [4] = some (6, 3939, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_396_1 : step 1 [112014] 5 3939 5 9 5 [4] = some (6, 11715, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_396_2 : step 2 [112014] 5 3939 5 9 5 [4] = some (6, 19491, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_396_3 : step 3 [112014] 5 3939 5 9 5 [4] = none := by
  decide +kernel

theorem step_396_4 : step 4 [112014] 5 3939 5 9 5 [4] = none := by
  decide +kernel

theorem step_396_5 : step 5 [112014] 5 3939 5 9 5 [4] = none := by
  decide +kernel

theorem shape_396 : search 186 [112014] 5 3939 5 9 5 9 [4] =
    (((((search 185 [112014] 6 3939 5 9 5 9 [4] ++ search 185 [112014] 6 11715 4 8 5 9 [2]) ++ search 185 [112014] 6 19491 3 5 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_396]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_396_0, step_396_1, step_396_2, step_396_3, step_396_4, step_396_5]

theorem empty_396 : search 186 [112014] 5 3939 5 9 5 9 [4] = [] := by
  rw [shape_396]
  rw [empty_397, leaf_404, empty_405]
  rfl
