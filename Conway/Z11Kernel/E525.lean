import Conway.Z11Kernel
import Conway.Z11Kernel.L526
import Conway.Z11Kernel.L527
import Conway.Z11Kernel.L528

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_525 : rowOpen [112014] 7 23811 3 5 [0] = true := by
  decide +kernel

theorem step_525_0 : step 0 [112014] 7 23811 3 5 5 [0] = some (8, 23811, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_525_1 : step 1 [112014] 7 23811 3 5 5 [0] = some (8, 303747, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_525_2 : step 2 [112014] 7 23811 3 5 5 [0] = some (8, 583683, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_525_3 : step 3 [112014] 7 23811 3 5 5 [0] = none := by
  decide +kernel

theorem step_525_4 : step 4 [112014] 7 23811 3 5 5 [0] = none := by
  decide +kernel

theorem step_525_5 : step 5 [112014] 7 23811 3 5 5 [0] = none := by
  decide +kernel

theorem shape_525 : search 184 [112014] 7 23811 3 5 5 9 [0] =
    (((((search 183 [112014] 8 23811 3 5 5 9 [0] ++ search 183 [112014] 8 303747 2 4 5 9 [0]) ++ search 183 [112014] 8 583683 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_525]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_525_0, step_525_1, step_525_2, step_525_3, step_525_4, step_525_5]

theorem empty_525 : search 184 [112014] 7 23811 3 5 5 9 [0] = [] := by
  rw [shape_525]
  rw [leaf_526, leaf_527, leaf_528]
  rfl
