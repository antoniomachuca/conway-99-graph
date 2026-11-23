import Conway.Z11Kernel
import Conway.Z11Kernel.L5241
import Conway.Z11Kernel.L5242
import Conway.Z11Kernel.L5243
import Conway.Z11Kernel.E5244
import Conway.Z11Kernel.L5264

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5240 : rowOpen [2015584, 4536434] 5 3026 8 22 [8, 10] = true := by
  decide +kernel

theorem step_5240_0 : step 0 [2015584, 4536434] 5 3026 8 22 5 [8, 10] = some (6, 3026, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_5240_1 : step 1 [2015584, 4536434] 5 3026 8 22 5 [8, 10] = some (6, 10802, 7, 21, 5, [7, 9]) := by
  decide +kernel

theorem step_5240_2 : step 2 [2015584, 4536434] 5 3026 8 22 5 [8, 10] = some (6, 18578, 6, 18, 5, [6, 8]) := by
  decide +kernel

theorem step_5240_3 : step 3 [2015584, 4536434] 5 3026 8 22 5 [8, 10] = some (6, 26354, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_5240_4 : step 4 [2015584, 4536434] 5 3026 8 22 5 [8, 10] = some (6, 34130, 4, 6, 5, [4, 6]) := by
  decide +kernel

theorem step_5240_5 : step 5 [2015584, 4536434] 5 3026 8 22 5 [8, 10] = none := by
  decide +kernel

theorem shape_5240 : search 178 [2015584, 4536434] 5 3026 8 22 5 9 [8, 10] =
    (((((search 177 [2015584, 4536434] 6 3026 8 22 5 9 [8, 10] ++ search 177 [2015584, 4536434] 6 10802 7 21 5 9 [7, 9]) ++ search 177 [2015584, 4536434] 6 18578 6 18 5 9 [6, 8]) ++ search 177 [2015584, 4536434] 6 26354 5 13 5 9 [5, 7]) ++ search 177 [2015584, 4536434] 6 34130 4 6 5 9 [4, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5240]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5240_0, step_5240_1, step_5240_2, step_5240_3, step_5240_4, step_5240_5]

theorem empty_5240 : search 178 [2015584, 4536434] 5 3026 8 22 5 9 [8, 10] = [] := by
  rw [shape_5240]
  rw [leaf_5241, leaf_5242, leaf_5243, empty_5244, leaf_5264]
  rfl
