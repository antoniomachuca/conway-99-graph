import Conway.Z11Kernel
import Conway.Z11Kernel.E464
import Conway.Z11Kernel.L473
import Conway.Z11Kernel.L474
import Conway.Z11Kernel.E475

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_463 : rowOpen [112014] 7 18411 3 9 [0] = true := by
  decide +kernel

theorem step_463_0 : step 0 [112014] 7 18411 3 9 5 [0] = some (8, 18411, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_463_1 : step 1 [112014] 7 18411 3 9 5 [0] = some (8, 298347, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_463_2 : step 2 [112014] 7 18411 3 9 5 [0] = some (8, 578283, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_463_3 : step 3 [112014] 7 18411 3 9 5 [0] = some (8, 858219, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_463_4 : step 4 [112014] 7 18411 3 9 5 [0] = none := by
  decide +kernel

theorem step_463_5 : step 5 [112014] 7 18411 3 9 5 [0] = none := by
  decide +kernel

theorem shape_463 : search 184 [112014] 7 18411 3 9 5 9 [0] =
    (((((search 183 [112014] 8 18411 3 9 5 9 [0] ++ search 183 [112014] 8 298347 2 8 5 9 [0]) ++ search 183 [112014] 8 578283 1 5 5 9 [0]) ++ search 183 [112014] 8 858219 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_463]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_463_0, step_463_1, step_463_2, step_463_3, step_463_4, step_463_5]

theorem empty_463 : search 184 [112014] 7 18411 3 9 5 9 [0] = [] := by
  rw [shape_463]
  rw [empty_464, leaf_473, leaf_474, empty_475]
  rfl
