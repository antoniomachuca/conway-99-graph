import Conway.Z11Kernel
import Conway.Z11Kernel.L5379
import Conway.Z11Kernel.L5380
import Conway.Z11Kernel.L5381
import Conway.Z11Kernel.E5382
import Conway.Z11Kernel.L5402

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5378 : rowOpen [2015584, 3836594] 5 3026 8 22 [8, 10] = true := by
  decide +kernel

theorem step_5378_0 : step 0 [2015584, 3836594] 5 3026 8 22 5 [8, 10] = some (6, 3026, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_5378_1 : step 1 [2015584, 3836594] 5 3026 8 22 5 [8, 10] = some (6, 10802, 7, 21, 5, [7, 9]) := by
  decide +kernel

theorem step_5378_2 : step 2 [2015584, 3836594] 5 3026 8 22 5 [8, 10] = some (6, 18578, 6, 18, 5, [6, 8]) := by
  decide +kernel

theorem step_5378_3 : step 3 [2015584, 3836594] 5 3026 8 22 5 [8, 10] = some (6, 26354, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_5378_4 : step 4 [2015584, 3836594] 5 3026 8 22 5 [8, 10] = some (6, 34130, 4, 6, 5, [4, 6]) := by
  decide +kernel

theorem step_5378_5 : step 5 [2015584, 3836594] 5 3026 8 22 5 [8, 10] = none := by
  decide +kernel

theorem shape_5378 : search 178 [2015584, 3836594] 5 3026 8 22 5 9 [8, 10] =
    (((((search 177 [2015584, 3836594] 6 3026 8 22 5 9 [8, 10] ++ search 177 [2015584, 3836594] 6 10802 7 21 5 9 [7, 9]) ++ search 177 [2015584, 3836594] 6 18578 6 18 5 9 [6, 8]) ++ search 177 [2015584, 3836594] 6 26354 5 13 5 9 [5, 7]) ++ search 177 [2015584, 3836594] 6 34130 4 6 5 9 [4, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5378]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5378_0, step_5378_1, step_5378_2, step_5378_3, step_5378_4, step_5378_5]

theorem empty_5378 : search 178 [2015584, 3836594] 5 3026 8 22 5 9 [8, 10] = [] := by
  rw [shape_5378]
  rw [leaf_5379, leaf_5380, leaf_5381, empty_5382, leaf_5402]
  rfl
