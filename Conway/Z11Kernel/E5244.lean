import Conway.Z11Kernel
import Conway.Z11Kernel.L5245
import Conway.Z11Kernel.L5246
import Conway.Z11Kernel.L5247
import Conway.Z11Kernel.E5248

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5244 : rowOpen [2015584, 4536434] 6 26354 5 13 [5, 7] = true := by
  decide +kernel

theorem step_5244_0 : step 0 [2015584, 4536434] 6 26354 5 13 5 [5, 7] = some (7, 26354, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_5244_1 : step 1 [2015584, 4536434] 6 26354 5 13 5 [5, 7] = some (7, 73010, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_5244_2 : step 2 [2015584, 4536434] 6 26354 5 13 5 [5, 7] = some (7, 119666, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_5244_3 : step 3 [2015584, 4536434] 6 26354 5 13 5 [5, 7] = some (7, 166322, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_5244_4 : step 4 [2015584, 4536434] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_5244_5 : step 5 [2015584, 4536434] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_5244 : search 177 [2015584, 4536434] 6 26354 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 4536434] 7 26354 5 13 5 9 [5, 7] ++ search 176 [2015584, 4536434] 7 73010 4 12 5 9 [4, 6]) ++ search 176 [2015584, 4536434] 7 119666 3 9 5 9 [3, 5]) ++ search 176 [2015584, 4536434] 7 166322 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5244]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5244_0, step_5244_1, step_5244_2, step_5244_3, step_5244_4, step_5244_5]

theorem empty_5244 : search 177 [2015584, 4536434] 6 26354 5 13 5 9 [5, 7] = [] := by
  rw [shape_5244]
  rw [leaf_5245, leaf_5246, leaf_5247, empty_5248]
  rfl
