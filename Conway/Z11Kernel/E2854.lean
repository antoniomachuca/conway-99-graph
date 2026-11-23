import Conway.Z11Kernel
import Conway.Z11Kernel.L2855
import Conway.Z11Kernel.E2856

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2854 : rowOpen [2015584, 5950154] 7 152282 2 2 [2, 6] = true := by
  decide +kernel

theorem step_2854_0 : step 0 [2015584, 5950154] 7 152282 2 2 5 [2, 6] = some (8, 152282, 2, 2, 5, [2, 6]) := by
  decide +kernel

theorem step_2854_1 : step 1 [2015584, 5950154] 7 152282 2 2 5 [2, 6] = some (8, 432218, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_2854_2 : step 2 [2015584, 5950154] 7 152282 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_2854_3 : step 3 [2015584, 5950154] 7 152282 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_2854_4 : step 4 [2015584, 5950154] 7 152282 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_2854_5 : step 5 [2015584, 5950154] 7 152282 2 2 5 [2, 6] = none := by
  decide +kernel

theorem shape_2854 : search 176 [2015584, 5950154] 7 152282 2 2 5 9 [2, 6] =
    (((((search 175 [2015584, 5950154] 8 152282 2 2 5 9 [2, 6] ++ search 175 [2015584, 5950154] 8 432218 1 1 5 9 [1, 3]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2854]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2854_0, step_2854_1, step_2854_2, step_2854_3, step_2854_4, step_2854_5]

theorem empty_2854 : search 176 [2015584, 5950154] 7 152282 2 2 5 9 [2, 6] = [] := by
  rw [shape_2854]
  rw [leaf_2855, empty_2856]
  rfl
