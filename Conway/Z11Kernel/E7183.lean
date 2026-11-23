import Conway.Z11Kernel
import Conway.Z11Kernel.L7184
import Conway.Z11Kernel.E7185
import Conway.Z11Kernel.L7359
import Conway.Z11Kernel.E7360
import Conway.Z11Kernel.L7530

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7183 : rowOpen [2015584] 5 1946 8 20 [8] = true := by
  decide +kernel

theorem step_7183_0 : step 0 [2015584] 5 1946 8 20 5 [8] = some (6, 1946, 8, 20, 5, [8]) := by
  decide +kernel

theorem step_7183_1 : step 1 [2015584] 5 1946 8 20 5 [8] = some (6, 9722, 7, 19, 5, [7]) := by
  decide +kernel

theorem step_7183_2 : step 2 [2015584] 5 1946 8 20 5 [8] = some (6, 17498, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_7183_3 : step 3 [2015584] 5 1946 8 20 5 [8] = some (6, 25274, 5, 11, 5, [5]) := by
  decide +kernel

theorem step_7183_4 : step 4 [2015584] 5 1946 8 20 5 [8] = some (6, 33050, 4, 4, 5, [4]) := by
  decide +kernel

theorem step_7183_5 : step 5 [2015584] 5 1946 8 20 5 [8] = none := by
  decide +kernel

theorem shape_7183 : search 186 [2015584] 5 1946 8 20 5 9 [8] =
    (((((search 185 [2015584] 6 1946 8 20 5 9 [8] ++ search 185 [2015584] 6 9722 7 19 5 9 [7]) ++ search 185 [2015584] 6 17498 6 16 5 9 [6]) ++ search 185 [2015584] 6 25274 5 11 5 9 [5]) ++ search 185 [2015584] 6 33050 4 4 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7183]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7183_0, step_7183_1, step_7183_2, step_7183_3, step_7183_4, step_7183_5]

theorem empty_7183 : search 186 [2015584] 5 1946 8 20 5 9 [8] = [] := by
  rw [shape_7183]
  rw [leaf_7184, empty_7185, leaf_7359, empty_7360, leaf_7530]
  rfl
