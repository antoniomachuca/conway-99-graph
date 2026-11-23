import Conway.Z11Kernel
import Conway.Z11Kernel.L5388
import Conway.Z11Kernel.L5389
import Conway.Z11Kernel.E5390

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5387 : rowOpen [2015584, 3836594] 8 866162 2 4 [2, 4] = true := by
  decide +kernel

theorem step_5387_0 : step 0 [2015584, 3836594] 8 866162 2 4 5 [2, 4] = some (9, 866162, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_5387_1 : step 1 [2015584, 3836594] 8 866162 2 4 5 [2, 4] = some (9, 2545778, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_5387_2 : step 2 [2015584, 3836594] 8 866162 2 4 5 [2, 4] = some (9, 4225394, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5387_3 : step 3 [2015584, 3836594] 8 866162 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5387_4 : step 4 [2015584, 3836594] 8 866162 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5387_5 : step 5 [2015584, 3836594] 8 866162 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_5387 : search 175 [2015584, 3836594] 8 866162 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 3836594] 9 866162 2 4 5 9 [2, 4] ++ search 174 [2015584, 3836594] 9 2545778 1 3 5 9 [1, 2]) ++ search 174 [2015584, 3836594] 9 4225394 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5387]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5387_0, step_5387_1, step_5387_2, step_5387_3, step_5387_4, step_5387_5]

theorem empty_5387 : search 175 [2015584, 3836594] 8 866162 2 4 5 9 [2, 4] = [] := by
  rw [shape_5387]
  rw [leaf_5388, leaf_5389, empty_5390]
  rfl
