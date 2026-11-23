import Conway.Z11Kernel
import Conway.Z11Kernel.L2851
import Conway.Z11Kernel.L2852
import Conway.Z11Kernel.L2853
import Conway.Z11Kernel.E2854

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2850 : rowOpen [2015584, 5950154] 6 12314 5 11 [5, 9] = true := by
  decide +kernel

theorem step_2850_0 : step 0 [2015584, 5950154] 6 12314 5 11 5 [5, 9] = some (7, 12314, 5, 11, 5, [5, 9]) := by
  decide +kernel

theorem step_2850_1 : step 1 [2015584, 5950154] 6 12314 5 11 5 [5, 9] = some (7, 58970, 4, 10, 5, [4, 8]) := by
  decide +kernel

theorem step_2850_2 : step 2 [2015584, 5950154] 6 12314 5 11 5 [5, 9] = some (7, 105626, 3, 7, 5, [3, 7]) := by
  decide +kernel

theorem step_2850_3 : step 3 [2015584, 5950154] 6 12314 5 11 5 [5, 9] = some (7, 152282, 2, 2, 5, [2, 6]) := by
  decide +kernel

theorem step_2850_4 : step 4 [2015584, 5950154] 6 12314 5 11 5 [5, 9] = none := by
  decide +kernel

theorem step_2850_5 : step 5 [2015584, 5950154] 6 12314 5 11 5 [5, 9] = none := by
  decide +kernel

theorem shape_2850 : search 177 [2015584, 5950154] 6 12314 5 11 5 9 [5, 9] =
    (((((search 176 [2015584, 5950154] 7 12314 5 11 5 9 [5, 9] ++ search 176 [2015584, 5950154] 7 58970 4 10 5 9 [4, 8]) ++ search 176 [2015584, 5950154] 7 105626 3 7 5 9 [3, 7]) ++ search 176 [2015584, 5950154] 7 152282 2 2 5 9 [2, 6]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2850]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2850_0, step_2850_1, step_2850_2, step_2850_3, step_2850_4, step_2850_5]

theorem empty_2850 : search 177 [2015584, 5950154] 6 12314 5 11 5 9 [5, 9] = [] := by
  rw [shape_2850]
  rw [leaf_2851, leaf_2852, leaf_2853, empty_2854]
  rfl
