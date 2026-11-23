import Conway.Z11Kernel
import Conway.Z11Kernel.L5384
import Conway.Z11Kernel.L5385
import Conway.Z11Kernel.L5386
import Conway.Z11Kernel.E5387

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5383 : rowOpen [2015584, 3836594] 7 26354 5 13 [5, 7] = true := by
  decide +kernel

theorem step_5383_0 : step 0 [2015584, 3836594] 7 26354 5 13 5 [5, 7] = some (8, 26354, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_5383_1 : step 1 [2015584, 3836594] 7 26354 5 13 5 [5, 7] = some (8, 306290, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_5383_2 : step 2 [2015584, 3836594] 7 26354 5 13 5 [5, 7] = some (8, 586226, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_5383_3 : step 3 [2015584, 3836594] 7 26354 5 13 5 [5, 7] = some (8, 866162, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_5383_4 : step 4 [2015584, 3836594] 7 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_5383_5 : step 5 [2015584, 3836594] 7 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_5383 : search 176 [2015584, 3836594] 7 26354 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 3836594] 8 26354 5 13 5 9 [5, 7] ++ search 175 [2015584, 3836594] 8 306290 4 12 5 9 [4, 6]) ++ search 175 [2015584, 3836594] 8 586226 3 9 5 9 [3, 5]) ++ search 175 [2015584, 3836594] 8 866162 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5383]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5383_0, step_5383_1, step_5383_2, step_5383_3, step_5383_4, step_5383_5]

theorem empty_5383 : search 176 [2015584, 3836594] 7 26354 5 13 5 9 [5, 7] = [] := by
  rw [shape_5383]
  rw [leaf_5384, leaf_5385, leaf_5386, empty_5387]
  rfl
