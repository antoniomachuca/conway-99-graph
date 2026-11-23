import Conway.Z11Kernel
import Conway.Z11Kernel.L3219
import Conway.Z11Kernel.L3220
import Conway.Z11Kernel.L3221
import Conway.Z11Kernel.E3222

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3218 : rowOpen [2015584, 7343354] 6 18794 5 13 [5, 7] = true := by
  decide +kernel

theorem step_3218_0 : step 0 [2015584, 7343354] 6 18794 5 13 5 [5, 7] = some (7, 18794, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_3218_1 : step 1 [2015584, 7343354] 6 18794 5 13 5 [5, 7] = some (7, 65450, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_3218_2 : step 2 [2015584, 7343354] 6 18794 5 13 5 [5, 7] = some (7, 112106, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_3218_3 : step 3 [2015584, 7343354] 6 18794 5 13 5 [5, 7] = some (7, 158762, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3218_4 : step 4 [2015584, 7343354] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3218_5 : step 5 [2015584, 7343354] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_3218 : search 177 [2015584, 7343354] 6 18794 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 7343354] 7 18794 5 13 5 9 [5, 7] ++ search 176 [2015584, 7343354] 7 65450 4 12 5 9 [4, 6]) ++ search 176 [2015584, 7343354] 7 112106 3 9 5 9 [3, 5]) ++ search 176 [2015584, 7343354] 7 158762 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3218]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3218_0, step_3218_1, step_3218_2, step_3218_3, step_3218_4, step_3218_5]

theorem empty_3218 : search 177 [2015584, 7343354] 6 18794 5 13 5 9 [5, 7] = [] := by
  rw [shape_3218]
  rw [leaf_3219, leaf_3220, leaf_3221, empty_3222]
  rfl
