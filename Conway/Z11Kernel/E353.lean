import Conway.Z11Kernel
import Conway.Z11Kernel.E354
import Conway.Z11Kernel.L363
import Conway.Z11Kernel.L364
import Conway.Z11Kernel.E365

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_353 : rowOpen [112014] 7 103731 3 9 [0] = true := by
  decide +kernel

theorem step_353_0 : step 0 [112014] 7 103731 3 9 5 [0] = some (8, 103731, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_353_1 : step 1 [112014] 7 103731 3 9 5 [0] = some (8, 383667, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_353_2 : step 2 [112014] 7 103731 3 9 5 [0] = some (8, 663603, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_353_3 : step 3 [112014] 7 103731 3 9 5 [0] = some (8, 943539, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_353_4 : step 4 [112014] 7 103731 3 9 5 [0] = none := by
  decide +kernel

theorem step_353_5 : step 5 [112014] 7 103731 3 9 5 [0] = none := by
  decide +kernel

theorem shape_353 : search 184 [112014] 7 103731 3 9 5 9 [0] =
    (((((search 183 [112014] 8 103731 3 9 5 9 [0] ++ search 183 [112014] 8 383667 2 8 5 9 [0]) ++ search 183 [112014] 8 663603 1 5 5 9 [0]) ++ search 183 [112014] 8 943539 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_353]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_353_0, step_353_1, step_353_2, step_353_3, step_353_4, step_353_5]

theorem empty_353 : search 184 [112014] 7 103731 3 9 5 9 [0] = [] := by
  rw [shape_353]
  rw [empty_354, leaf_363, leaf_364, empty_365]
  rfl
