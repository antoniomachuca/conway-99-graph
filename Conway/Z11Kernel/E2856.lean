import Conway.Z11Kernel
import Conway.Z11Kernel.L2857
import Conway.Z11Kernel.E2858

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2856 : rowOpen [2015584, 5950154] 8 432218 1 1 [1, 3] = true := by
  decide +kernel

theorem step_2856_0 : step 0 [2015584, 5950154] 8 432218 1 1 5 [1, 3] = some (9, 432218, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_2856_1 : step 1 [2015584, 5950154] 8 432218 1 1 5 [1, 3] = some (9, 2111834, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_2856_2 : step 2 [2015584, 5950154] 8 432218 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_2856_3 : step 3 [2015584, 5950154] 8 432218 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_2856_4 : step 4 [2015584, 5950154] 8 432218 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_2856_5 : step 5 [2015584, 5950154] 8 432218 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_2856 : search 175 [2015584, 5950154] 8 432218 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5950154] 9 432218 1 1 5 9 [1, 3] ++ search 174 [2015584, 5950154] 9 2111834 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2856]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2856_0, step_2856_1, step_2856_2, step_2856_3, step_2856_4, step_2856_5]

theorem empty_2856 : search 175 [2015584, 5950154] 8 432218 1 1 5 9 [1, 3] = [] := by
  rw [shape_2856]
  rw [leaf_2857, empty_2858]
  rfl
