import Conway.Z11Kernel
import Conway.Z11Kernel.L393
import Conway.Z11Kernel.L394
import Conway.Z11Kernel.L395

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_392 : rowOpen [112014] 7 25971 3 5 [0] = true := by
  decide +kernel

theorem step_392_0 : step 0 [112014] 7 25971 3 5 5 [0] = some (8, 25971, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_392_1 : step 1 [112014] 7 25971 3 5 5 [0] = some (8, 305907, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_392_2 : step 2 [112014] 7 25971 3 5 5 [0] = some (8, 585843, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_392_3 : step 3 [112014] 7 25971 3 5 5 [0] = none := by
  decide +kernel

theorem step_392_4 : step 4 [112014] 7 25971 3 5 5 [0] = none := by
  decide +kernel

theorem step_392_5 : step 5 [112014] 7 25971 3 5 5 [0] = none := by
  decide +kernel

theorem shape_392 : search 184 [112014] 7 25971 3 5 5 9 [0] =
    (((((search 183 [112014] 8 25971 3 5 5 9 [0] ++ search 183 [112014] 8 305907 2 4 5 9 [0]) ++ search 183 [112014] 8 585843 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_392]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_392_0, step_392_1, step_392_2, step_392_3, step_392_4, step_392_5]

theorem empty_392 : search 184 [112014] 7 25971 3 5 5 9 [0] = [] := by
  rw [shape_392]
  rw [leaf_393, leaf_394, leaf_395]
  rfl
