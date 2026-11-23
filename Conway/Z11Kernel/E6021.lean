import Conway.Z11Kernel
import Conway.Z11Kernel.L6022
import Conway.Z11Kernel.L6023
import Conway.Z11Kernel.L6024
import Conway.Z11Kernel.L6025
import Conway.Z11Kernel.L6026
import Conway.Z11Kernel.L6027

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6021 : rowOpen [2015584, 3719954, 4342034] 4 85 9 25 [9, 18, 18] = true := by
  decide +kernel

theorem step_6021_0 : step 0 [2015584, 3719954, 4342034] 4 85 9 25 5 [9, 18, 18] = some (5, 85, 9, 25, 5, [9, 18, 18]) := by
  decide +kernel

theorem step_6021_1 : step 1 [2015584, 3719954, 4342034] 4 85 9 25 5 [9, 18, 18] = some (5, 1381, 8, 24, 5, [8, 16, 16]) := by
  decide +kernel

theorem step_6021_2 : step 2 [2015584, 3719954, 4342034] 4 85 9 25 5 [9, 18, 18] = some (5, 2677, 7, 21, 5, [7, 14, 14]) := by
  decide +kernel

theorem step_6021_3 : step 3 [2015584, 3719954, 4342034] 4 85 9 25 5 [9, 18, 18] = some (5, 3973, 6, 16, 5, [6, 12, 12]) := by
  decide +kernel

theorem step_6021_4 : step 4 [2015584, 3719954, 4342034] 4 85 9 25 5 [9, 18, 18] = some (5, 5269, 5, 9, 5, [5, 10, 10]) := by
  decide +kernel

theorem step_6021_5 : step 5 [2015584, 3719954, 4342034] 4 85 9 25 5 [9, 18, 18] = some (5, 6565, 4, 0, 5, [4, 8, 8]) := by
  decide +kernel

theorem shape_6021 : search 172 [2015584, 3719954, 4342034] 4 85 9 25 5 9 [9, 18, 18] =
    (((((search 171 [2015584, 3719954, 4342034] 5 85 9 25 5 9 [9, 18, 18] ++ search 171 [2015584, 3719954, 4342034] 5 1381 8 24 5 9 [8, 16, 16]) ++ search 171 [2015584, 3719954, 4342034] 5 2677 7 21 5 9 [7, 14, 14]) ++ search 171 [2015584, 3719954, 4342034] 5 3973 6 16 5 9 [6, 12, 12]) ++ search 171 [2015584, 3719954, 4342034] 5 5269 5 9 5 9 [5, 10, 10]) ++ search 171 [2015584, 3719954, 4342034] 5 6565 4 0 5 9 [4, 8, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6021]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6021_0, step_6021_1, step_6021_2, step_6021_3, step_6021_4, step_6021_5]

theorem empty_6021 : search 172 [2015584, 3719954, 4342034] 4 85 9 25 5 9 [9, 18, 18] = [] := by
  rw [shape_6021]
  rw [leaf_6022, leaf_6023, leaf_6024, leaf_6025, leaf_6026, leaf_6027]
  rfl
