import Conway.Z11Kernel
import Conway.Z11Kernel.E6128
import Conway.Z11Kernel.L6282
import Conway.Z11Kernel.E6283
import Conway.Z11Kernel.E6547
import Conway.Z11Kernel.L6680

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6127 : rowOpen [2015584] 5 4322 7 17 [7] = true := by
  decide +kernel

theorem step_6127_0 : step 0 [2015584] 5 4322 7 17 5 [7] = some (6, 4322, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_6127_1 : step 1 [2015584] 5 4322 7 17 5 [7] = some (6, 12098, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_6127_2 : step 2 [2015584] 5 4322 7 17 5 [7] = some (6, 19874, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_6127_3 : step 3 [2015584] 5 4322 7 17 5 [7] = some (6, 27650, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_6127_4 : step 4 [2015584] 5 4322 7 17 5 [7] = some (6, 35426, 3, 1, 5, [3]) := by
  decide +kernel

theorem step_6127_5 : step 5 [2015584] 5 4322 7 17 5 [7] = none := by
  decide +kernel

theorem shape_6127 : search 186 [2015584] 5 4322 7 17 5 9 [7] =
    (((((search 185 [2015584] 6 4322 7 17 5 9 [7] ++ search 185 [2015584] 6 12098 6 16 5 9 [6]) ++ search 185 [2015584] 6 19874 5 13 5 9 [5]) ++ search 185 [2015584] 6 27650 4 8 5 9 [4]) ++ search 185 [2015584] 6 35426 3 1 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6127]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6127_0, step_6127_1, step_6127_2, step_6127_3, step_6127_4, step_6127_5]

theorem empty_6127 : search 186 [2015584] 5 4322 7 17 5 9 [7] = [] := by
  rw [shape_6127]
  rw [empty_6128, leaf_6282, empty_6283, empty_6547, leaf_6680]
  rfl
