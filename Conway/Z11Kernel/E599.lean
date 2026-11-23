import Conway.Z11Kernel
import Conway.Z11Kernel.L600
import Conway.Z11Kernel.L601
import Conway.Z11Kernel.E602

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_599 : rowOpen [112014] 6 699 5 9 [4] = true := by
  decide +kernel

theorem step_599_0 : step 0 [112014] 6 699 5 9 5 [4] = some (7, 699, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_599_1 : step 1 [112014] 6 699 5 9 5 [4] = some (7, 47355, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_599_2 : step 2 [112014] 6 699 5 9 5 [4] = some (7, 94011, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_599_3 : step 3 [112014] 6 699 5 9 5 [4] = none := by
  decide +kernel

theorem step_599_4 : step 4 [112014] 6 699 5 9 5 [4] = none := by
  decide +kernel

theorem step_599_5 : step 5 [112014] 6 699 5 9 5 [4] = none := by
  decide +kernel

theorem shape_599 : search 185 [112014] 6 699 5 9 5 9 [4] =
    (((((search 184 [112014] 7 699 5 9 5 9 [4] ++ search 184 [112014] 7 47355 4 8 5 9 [2]) ++ search 184 [112014] 7 94011 3 5 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_599]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_599_0, step_599_1, step_599_2, step_599_3, step_599_4, step_599_5]

theorem empty_599 : search 185 [112014] 6 699 5 9 5 9 [4] = [] := by
  rw [shape_599]
  rw [leaf_600, leaf_601, empty_602]
  rfl
