import Conway.Z11Kernel
import Conway.Z11Kernel.L6129
import Conway.Z11Kernel.L6130
import Conway.Z11Kernel.E6131
import Conway.Z11Kernel.E6228
import Conway.Z11Kernel.L6281

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6128 : rowOpen [2015584] 6 4322 7 17 [7] = true := by
  decide +kernel

theorem step_6128_0 : step 0 [2015584] 6 4322 7 17 5 [7] = some (7, 4322, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_6128_1 : step 1 [2015584] 6 4322 7 17 5 [7] = some (7, 50978, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_6128_2 : step 2 [2015584] 6 4322 7 17 5 [7] = some (7, 97634, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_6128_3 : step 3 [2015584] 6 4322 7 17 5 [7] = some (7, 144290, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_6128_4 : step 4 [2015584] 6 4322 7 17 5 [7] = some (7, 190946, 3, 1, 5, [3]) := by
  decide +kernel

theorem step_6128_5 : step 5 [2015584] 6 4322 7 17 5 [7] = none := by
  decide +kernel

theorem shape_6128 : search 185 [2015584] 6 4322 7 17 5 9 [7] =
    (((((search 184 [2015584] 7 4322 7 17 5 9 [7] ++ search 184 [2015584] 7 50978 6 16 5 9 [6]) ++ search 184 [2015584] 7 97634 5 13 5 9 [5]) ++ search 184 [2015584] 7 144290 4 8 5 9 [4]) ++ search 184 [2015584] 7 190946 3 1 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6128]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6128_0, step_6128_1, step_6128_2, step_6128_3, step_6128_4, step_6128_5]

theorem empty_6128 : search 185 [2015584] 6 4322 7 17 5 9 [7] = [] := by
  rw [shape_6128]
  rw [leaf_6129, leaf_6130, empty_6131, empty_6228, leaf_6281]
  rfl
