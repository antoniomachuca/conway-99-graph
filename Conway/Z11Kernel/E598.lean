import Conway.Z11Kernel
import Conway.Z11Kernel.E599
import Conway.Z11Kernel.L606
import Conway.Z11Kernel.E607

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_598 : rowOpen [112014] 5 699 5 9 [4] = true := by
  decide +kernel

theorem step_598_0 : step 0 [112014] 5 699 5 9 5 [4] = some (6, 699, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_598_1 : step 1 [112014] 5 699 5 9 5 [4] = some (6, 8475, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_598_2 : step 2 [112014] 5 699 5 9 5 [4] = some (6, 16251, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_598_3 : step 3 [112014] 5 699 5 9 5 [4] = none := by
  decide +kernel

theorem step_598_4 : step 4 [112014] 5 699 5 9 5 [4] = none := by
  decide +kernel

theorem step_598_5 : step 5 [112014] 5 699 5 9 5 [4] = none := by
  decide +kernel

theorem shape_598 : search 186 [112014] 5 699 5 9 5 9 [4] =
    (((((search 185 [112014] 6 699 5 9 5 9 [4] ++ search 185 [112014] 6 8475 4 8 5 9 [2]) ++ search 185 [112014] 6 16251 3 5 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_598]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_598_0, step_598_1, step_598_2, step_598_3, step_598_4, step_598_5]

theorem empty_598 : search 186 [112014] 5 699 5 9 5 9 [4] = [] := by
  rw [shape_598]
  rw [empty_599, leaf_606, empty_607]
  rfl
