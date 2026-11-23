import Conway.Z11Kernel
import Conway.Z11Kernel.L8346
import Conway.Z11Kernel.L8347
import Conway.Z11Kernel.L8348
import Conway.Z11Kernel.L8349

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8345 : rowOpen [2015584, 2111834, 5950154] 4 487 7 17 [7, 11, 17] = true := by
  decide +kernel

theorem step_8345_0 : step 0 [2015584, 2111834, 5950154] 4 487 7 17 5 [7, 11, 17] = some (5, 487, 7, 17, 5, [7, 11, 17]) := by
  decide +kernel

theorem step_8345_1 : step 1 [2015584, 2111834, 5950154] 4 487 7 17 5 [7, 11, 17] = some (5, 1783, 6, 16, 5, [6, 8, 16]) := by
  decide +kernel

theorem step_8345_2 : step 2 [2015584, 2111834, 5950154] 4 487 7 17 5 [7, 11, 17] = some (5, 3079, 5, 13, 5, [5, 5, 15]) := by
  decide +kernel

theorem step_8345_3 : step 3 [2015584, 2111834, 5950154] 4 487 7 17 5 [7, 11, 17] = some (5, 4375, 4, 8, 5, [4, 2, 14]) := by
  decide +kernel

theorem step_8345_4 : step 4 [2015584, 2111834, 5950154] 4 487 7 17 5 [7, 11, 17] = none := by
  decide +kernel

theorem step_8345_5 : step 5 [2015584, 2111834, 5950154] 4 487 7 17 5 [7, 11, 17] = none := by
  decide +kernel

theorem shape_8345 : search 172 [2015584, 2111834, 5950154] 4 487 7 17 5 9 [7, 11, 17] =
    (((((search 171 [2015584, 2111834, 5950154] 5 487 7 17 5 9 [7, 11, 17] ++ search 171 [2015584, 2111834, 5950154] 5 1783 6 16 5 9 [6, 8, 16]) ++ search 171 [2015584, 2111834, 5950154] 5 3079 5 13 5 9 [5, 5, 15]) ++ search 171 [2015584, 2111834, 5950154] 5 4375 4 8 5 9 [4, 2, 14]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8345]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8345_0, step_8345_1, step_8345_2, step_8345_3, step_8345_4, step_8345_5]

theorem empty_8345 : search 172 [2015584, 2111834, 5950154] 4 487 7 17 5 9 [7, 11, 17] = [] := by
  rw [shape_8345]
  rw [leaf_8346, leaf_8347, leaf_8348, leaf_8349]
  rfl
