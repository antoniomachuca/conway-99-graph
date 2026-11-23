import Conway.Z11Kernel
import Conway.Z11Kernel.L5084
import Conway.Z11Kernel.L5085
import Conway.Z11Kernel.E5086
import Conway.Z11Kernel.E5129

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5083 : rowOpen [2015584] 7 142994 5 13 [5] = true := by
  decide +kernel

theorem step_5083_0 : step 0 [2015584] 7 142994 5 13 5 [5] = some (8, 142994, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_5083_1 : step 1 [2015584] 7 142994 5 13 5 [5] = some (8, 422930, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_5083_2 : step 2 [2015584] 7 142994 5 13 5 [5] = some (8, 702866, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_5083_3 : step 3 [2015584] 7 142994 5 13 5 [5] = some (8, 982802, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_5083_4 : step 4 [2015584] 7 142994 5 13 5 [5] = none := by
  decide +kernel

theorem step_5083_5 : step 5 [2015584] 7 142994 5 13 5 [5] = none := by
  decide +kernel

theorem shape_5083 : search 184 [2015584] 7 142994 5 13 5 9 [5] =
    (((((search 183 [2015584] 8 142994 5 13 5 9 [5] ++ search 183 [2015584] 8 422930 4 12 5 9 [4]) ++ search 183 [2015584] 8 702866 3 9 5 9 [3]) ++ search 183 [2015584] 8 982802 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5083]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5083_0, step_5083_1, step_5083_2, step_5083_3, step_5083_4, step_5083_5]

theorem empty_5083 : search 184 [2015584] 7 142994 5 13 5 9 [5] = [] := by
  rw [shape_5083]
  rw [leaf_5084, leaf_5085, empty_5086, empty_5129]
  rfl
