import Conway.Z11Kernel
import Conway.Z11Kernel.L5342
import Conway.Z11Kernel.L5343
import Conway.Z11Kernel.E5344
import Conway.Z11Kernel.L5354

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5341 : rowOpen [2015584, 2903474] 6 26354 5 13 [5, 7] = true := by
  decide +kernel

theorem step_5341_0 : step 0 [2015584, 2903474] 6 26354 5 13 5 [5, 7] = some (7, 26354, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_5341_1 : step 1 [2015584, 2903474] 6 26354 5 13 5 [5, 7] = some (7, 73010, 4, 12, 5, [4, 5]) := by
  decide +kernel

theorem step_5341_2 : step 2 [2015584, 2903474] 6 26354 5 13 5 [5, 7] = some (7, 119666, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_5341_3 : step 3 [2015584, 2903474] 6 26354 5 13 5 [5, 7] = some (7, 166322, 2, 4, 5, [2, 1]) := by
  decide +kernel

theorem step_5341_4 : step 4 [2015584, 2903474] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_5341_5 : step 5 [2015584, 2903474] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_5341 : search 177 [2015584, 2903474] 6 26354 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 2903474] 7 26354 5 13 5 9 [5, 7] ++ search 176 [2015584, 2903474] 7 73010 4 12 5 9 [4, 5]) ++ search 176 [2015584, 2903474] 7 119666 3 9 5 9 [3, 3]) ++ search 176 [2015584, 2903474] 7 166322 2 4 5 9 [2, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5341]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5341_0, step_5341_1, step_5341_2, step_5341_3, step_5341_4, step_5341_5]

theorem empty_5341 : search 177 [2015584, 2903474] 6 26354 5 13 5 9 [5, 7] = [] := by
  rw [shape_5341]
  rw [leaf_5342, leaf_5343, empty_5344, leaf_5354]
  rfl
