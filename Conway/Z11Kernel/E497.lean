import Conway.Z11Kernel
import Conway.Z11Kernel.L498
import Conway.Z11Kernel.L499
import Conway.Z11Kernel.L500
import Conway.Z11Kernel.E501

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_497 : rowOpen [112014] 8 101571 3 9 [0] = true := by
  decide +kernel

theorem step_497_0 : step 0 [112014] 8 101571 3 9 5 [0] = some (9, 101571, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_497_1 : step 1 [112014] 8 101571 3 9 5 [0] = some (9, 1781187, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_497_2 : step 2 [112014] 8 101571 3 9 5 [0] = some (9, 3460803, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_497_3 : step 3 [112014] 8 101571 3 9 5 [0] = some (9, 5140419, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_497_4 : step 4 [112014] 8 101571 3 9 5 [0] = none := by
  decide +kernel

theorem step_497_5 : step 5 [112014] 8 101571 3 9 5 [0] = none := by
  decide +kernel

theorem shape_497 : search 183 [112014] 8 101571 3 9 5 9 [0] =
    (((((search 182 [112014] 9 101571 3 9 5 9 [0] ++ search 182 [112014] 9 1781187 2 8 5 9 [0]) ++ search 182 [112014] 9 3460803 1 5 5 9 [0]) ++ search 182 [112014] 9 5140419 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_497]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_497_0, step_497_1, step_497_2, step_497_3, step_497_4, step_497_5]

theorem empty_497 : search 183 [112014] 8 101571 3 9 5 9 [0] = [] := by
  rw [shape_497]
  rw [leaf_498, leaf_499, leaf_500, empty_501]
  rfl
