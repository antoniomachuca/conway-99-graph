import Conway.Z11Kernel
import Conway.Z11Kernel.E342
import Conway.Z11Kernel.E350
import Conway.Z11Kernel.E371
import Conway.Z11Kernel.E391

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_341 : rowOpen [112014] 5 2643 6 14 [6] = true := by
  decide +kernel

theorem step_341_0 : step 0 [112014] 5 2643 6 14 5 [6] = some (6, 2643, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_341_1 : step 1 [112014] 5 2643 6 14 5 [6] = some (6, 10419, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_341_2 : step 2 [112014] 5 2643 6 14 5 [6] = some (6, 18195, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_341_3 : step 3 [112014] 5 2643 6 14 5 [6] = some (6, 25971, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_341_4 : step 4 [112014] 5 2643 6 14 5 [6] = none := by
  decide +kernel

theorem step_341_5 : step 5 [112014] 5 2643 6 14 5 [6] = none := by
  decide +kernel

theorem shape_341 : search 186 [112014] 5 2643 6 14 5 9 [6] =
    (((((search 185 [112014] 6 2643 6 14 5 9 [6] ++ search 185 [112014] 6 10419 5 13 5 9 [4]) ++ search 185 [112014] 6 18195 4 10 5 9 [2]) ++ search 185 [112014] 6 25971 3 5 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_341]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_341_0, step_341_1, step_341_2, step_341_3, step_341_4, step_341_5]

theorem empty_341 : search 186 [112014] 5 2643 6 14 5 9 [6] = [] := by
  rw [shape_341]
  rw [empty_342, empty_350, empty_371, empty_391]
  rfl
