import Conway.Z11Kernel
import Conway.Z11Kernel.L146
import Conway.Z11Kernel.E147

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_145 : rowOpen [112014] 7 196167 2 2 [0] = true := by
  decide +kernel

theorem step_145_0 : step 0 [112014] 7 196167 2 2 5 [0] = some (8, 196167, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_145_1 : step 1 [112014] 7 196167 2 2 5 [0] = some (8, 476103, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_145_2 : step 2 [112014] 7 196167 2 2 5 [0] = none := by
  decide +kernel

theorem step_145_3 : step 3 [112014] 7 196167 2 2 5 [0] = none := by
  decide +kernel

theorem step_145_4 : step 4 [112014] 7 196167 2 2 5 [0] = none := by
  decide +kernel

theorem step_145_5 : step 5 [112014] 7 196167 2 2 5 [0] = none := by
  decide +kernel

theorem shape_145 : search 184 [112014] 7 196167 2 2 5 9 [0] =
    (((((search 183 [112014] 8 196167 2 2 5 9 [0] ++ search 183 [112014] 8 476103 1 1 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_145]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_145_0, step_145_1, step_145_2, step_145_3, step_145_4, step_145_5]

theorem empty_145 : search 184 [112014] 7 196167 2 2 5 9 [0] = [] := by
  rw [shape_145]
  rw [leaf_146, empty_147]
  rfl
