import Conway.Z11Kernel
import Conway.Z11Kernel.E444
import Conway.Z11Kernel.L453
import Conway.Z11Kernel.L454
import Conway.Z11Kernel.E455

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_443 : rowOpen [112014] 7 96171 3 9 [0] = true := by
  decide +kernel

theorem step_443_0 : step 0 [112014] 7 96171 3 9 5 [0] = some (8, 96171, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_443_1 : step 1 [112014] 7 96171 3 9 5 [0] = some (8, 376107, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_443_2 : step 2 [112014] 7 96171 3 9 5 [0] = some (8, 656043, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_443_3 : step 3 [112014] 7 96171 3 9 5 [0] = some (8, 935979, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_443_4 : step 4 [112014] 7 96171 3 9 5 [0] = none := by
  decide +kernel

theorem step_443_5 : step 5 [112014] 7 96171 3 9 5 [0] = none := by
  decide +kernel

theorem shape_443 : search 184 [112014] 7 96171 3 9 5 9 [0] =
    (((((search 183 [112014] 8 96171 3 9 5 9 [0] ++ search 183 [112014] 8 376107 2 8 5 9 [0]) ++ search 183 [112014] 8 656043 1 5 5 9 [0]) ++ search 183 [112014] 8 935979 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_443]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_443_0, step_443_1, step_443_2, step_443_3, step_443_4, step_443_5]

theorem empty_443 : search 184 [112014] 7 96171 3 9 5 9 [0] = [] := by
  rw [shape_443]
  rw [empty_444, leaf_453, leaf_454, empty_455]
  rfl
