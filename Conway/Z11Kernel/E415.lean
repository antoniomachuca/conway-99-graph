import Conway.Z11Kernel
import Conway.Z11Kernel.L416
import Conway.Z11Kernel.L417
import Conway.Z11Kernel.E418

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_415 : rowOpen [112014] 6 15819 5 13 [4] = true := by
  decide +kernel

theorem step_415_0 : step 0 [112014] 6 15819 5 13 5 [4] = some (7, 15819, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_415_1 : step 1 [112014] 6 15819 5 13 5 [4] = some (7, 62475, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_415_2 : step 2 [112014] 6 15819 5 13 5 [4] = some (7, 109131, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_415_3 : step 3 [112014] 6 15819 5 13 5 [4] = none := by
  decide +kernel

theorem step_415_4 : step 4 [112014] 6 15819 5 13 5 [4] = none := by
  decide +kernel

theorem step_415_5 : step 5 [112014] 6 15819 5 13 5 [4] = none := by
  decide +kernel

theorem shape_415 : search 185 [112014] 6 15819 5 13 5 9 [4] =
    (((((search 184 [112014] 7 15819 5 13 5 9 [4] ++ search 184 [112014] 7 62475 4 12 5 9 [2]) ++ search 184 [112014] 7 109131 3 9 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_415]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_415_0, step_415_1, step_415_2, step_415_3, step_415_4, step_415_5]

theorem empty_415 : search 185 [112014] 6 15819 5 13 5 9 [4] = [] := by
  rw [shape_415]
  rw [leaf_416, leaf_417, empty_418]
  rfl
