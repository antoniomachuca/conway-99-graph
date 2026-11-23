import Conway.Z11Kernel
import Conway.Z11Kernel.L8316
import Conway.Z11Kernel.E8317

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8315 : rowOpen [2015584] 8 432218 1 1 [1] = true := by
  decide +kernel

theorem step_8315_0 : step 0 [2015584] 8 432218 1 1 5 [1] = some (9, 432218, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_8315_1 : step 1 [2015584] 8 432218 1 1 5 [1] = some (9, 2111834, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_8315_2 : step 2 [2015584] 8 432218 1 1 5 [1] = none := by
  decide +kernel

theorem step_8315_3 : step 3 [2015584] 8 432218 1 1 5 [1] = none := by
  decide +kernel

theorem step_8315_4 : step 4 [2015584] 8 432218 1 1 5 [1] = none := by
  decide +kernel

theorem step_8315_5 : step 5 [2015584] 8 432218 1 1 5 [1] = none := by
  decide +kernel

theorem shape_8315 : search 183 [2015584] 8 432218 1 1 5 9 [1] =
    (((((search 182 [2015584] 9 432218 1 1 5 9 [1] ++ search 182 [2015584] 9 2111834 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8315]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8315_0, step_8315_1, step_8315_2, step_8315_3, step_8315_4, step_8315_5]

theorem empty_8315 : search 183 [2015584] 8 432218 1 1 5 9 [1] = [] := by
  rw [shape_8315]
  rw [leaf_8316, empty_8317]
  rfl
