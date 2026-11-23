import Conway.Z11Kernel
import Conway.Z11Kernel.L100
import Conway.Z11Kernel.E101
import Conway.Z11Kernel.L109
import Conway.Z11Kernel.L110

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_99 : rowOpen [112014] 5 4143 6 14 [8] = true := by
  decide +kernel

theorem step_99_0 : step 0 [112014] 5 4143 6 14 5 [8] = some (6, 4143, 6, 14, 5, [8]) := by
  decide +kernel

theorem step_99_1 : step 1 [112014] 5 4143 6 14 5 [8] = some (6, 11919, 5, 13, 5, [6]) := by
  decide +kernel

theorem step_99_2 : step 2 [112014] 5 4143 6 14 5 [8] = some (6, 19695, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_99_3 : step 3 [112014] 5 4143 6 14 5 [8] = some (6, 27471, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_99_4 : step 4 [112014] 5 4143 6 14 5 [8] = none := by
  decide +kernel

theorem step_99_5 : step 5 [112014] 5 4143 6 14 5 [8] = none := by
  decide +kernel

theorem shape_99 : search 186 [112014] 5 4143 6 14 5 9 [8] =
    (((((search 185 [112014] 6 4143 6 14 5 9 [8] ++ search 185 [112014] 6 11919 5 13 5 9 [6]) ++ search 185 [112014] 6 19695 4 10 5 9 [4]) ++ search 185 [112014] 6 27471 3 5 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_99]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_99_0, step_99_1, step_99_2, step_99_3, step_99_4, step_99_5]

theorem empty_99 : search 186 [112014] 5 4143 6 14 5 9 [8] = [] := by
  rw [shape_99]
  rw [leaf_100, empty_101, leaf_109, leaf_110]
  rfl
