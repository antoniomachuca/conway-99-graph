import Conway.Z11Kernel
import Conway.Z11Kernel.L5346
import Conway.Z11Kernel.L5347
import Conway.Z11Kernel.L5348
import Conway.Z11Kernel.E5349

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5345 : rowOpen [2015584, 2903474] 8 119666 3 9 [3, 3] = true := by
  decide +kernel

theorem step_5345_0 : step 0 [2015584, 2903474] 8 119666 3 9 5 [3, 3] = some (9, 119666, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_5345_1 : step 1 [2015584, 2903474] 8 119666 3 9 5 [3, 3] = some (9, 1799282, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_5345_2 : step 2 [2015584, 2903474] 8 119666 3 9 5 [3, 3] = some (9, 3478898, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_5345_3 : step 3 [2015584, 2903474] 8 119666 3 9 5 [3, 3] = some (9, 5158514, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5345_4 : step 4 [2015584, 2903474] 8 119666 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_5345_5 : step 5 [2015584, 2903474] 8 119666 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_5345 : search 175 [2015584, 2903474] 8 119666 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2903474] 9 119666 3 9 5 9 [3, 3] ++ search 174 [2015584, 2903474] 9 1799282 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2903474] 9 3478898 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2903474] 9 5158514 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5345]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5345_0, step_5345_1, step_5345_2, step_5345_3, step_5345_4, step_5345_5]

theorem empty_5345 : search 175 [2015584, 2903474] 8 119666 3 9 5 9 [3, 3] = [] := by
  rw [shape_5345]
  rw [leaf_5346, leaf_5347, leaf_5348, empty_5349]
  rfl
