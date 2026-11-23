import Conway.Z11Kernel
import Conway.Z11Kernel.L6005
import Conway.Z11Kernel.L6006
import Conway.Z11Kernel.E6007
import Conway.Z11Kernel.L6033
import Conway.Z11Kernel.L6034
import Conway.Z11Kernel.L6035

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6004 : rowOpen [2015584, 3719954] 4 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_6004_0 : step 0 [2015584, 3719954] 4 434 10 26 5 [10, 14] = some (5, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_6004_1 : step 1 [2015584, 3719954] 4 434 10 26 5 [10, 14] = some (5, 1730, 9, 25, 5, [9, 12]) := by
  decide +kernel

theorem step_6004_2 : step 2 [2015584, 3719954] 4 434 10 26 5 [10, 14] = some (5, 3026, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_6004_3 : step 3 [2015584, 3719954] 4 434 10 26 5 [10, 14] = some (5, 4322, 7, 17, 5, [7, 8]) := by
  decide +kernel

theorem step_6004_4 : step 4 [2015584, 3719954] 4 434 10 26 5 [10, 14] = some (5, 5618, 6, 10, 5, [6, 6]) := by
  decide +kernel

theorem step_6004_5 : step 5 [2015584, 3719954] 4 434 10 26 5 [10, 14] = some (5, 6914, 5, 1, 5, [5, 4]) := by
  decide +kernel

theorem shape_6004 : search 179 [2015584, 3719954] 4 434 10 26 5 9 [10, 14] =
    (((((search 178 [2015584, 3719954] 5 434 10 26 5 9 [10, 14] ++ search 178 [2015584, 3719954] 5 1730 9 25 5 9 [9, 12]) ++ search 178 [2015584, 3719954] 5 3026 8 22 5 9 [8, 10]) ++ search 178 [2015584, 3719954] 5 4322 7 17 5 9 [7, 8]) ++ search 178 [2015584, 3719954] 5 5618 6 10 5 9 [6, 6]) ++ search 178 [2015584, 3719954] 5 6914 5 1 5 9 [5, 4]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6004]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6004_0, step_6004_1, step_6004_2, step_6004_3, step_6004_4, step_6004_5]

theorem empty_6004 : search 179 [2015584, 3719954] 4 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_6004]
  rw [leaf_6005, leaf_6006, empty_6007, leaf_6033, leaf_6034, leaf_6035]
  rfl
