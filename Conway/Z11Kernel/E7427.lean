import Conway.Z11Kernel
import Conway.Z11Kernel.L7428
import Conway.Z11Kernel.L7429
import Conway.Z11Kernel.L7430
import Conway.Z11Kernel.E7431
import Conway.Z11Kernel.L7463
import Conway.Z11Kernel.L7464

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7427 : rowOpen [2015584, 2591354] 4 218 11 29 [11, 15] = true := by
  decide +kernel

theorem step_7427_0 : step 0 [2015584, 2591354] 4 218 11 29 5 [11, 15] = some (5, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_7427_1 : step 1 [2015584, 2591354] 4 218 11 29 5 [11, 15] = some (5, 1514, 10, 28, 5, [10, 14]) := by
  decide +kernel

theorem step_7427_2 : step 2 [2015584, 2591354] 4 218 11 29 5 [11, 15] = some (5, 2810, 9, 25, 5, [9, 13]) := by
  decide +kernel

theorem step_7427_3 : step 3 [2015584, 2591354] 4 218 11 29 5 [11, 15] = some (5, 4106, 8, 20, 5, [8, 12]) := by
  decide +kernel

theorem step_7427_4 : step 4 [2015584, 2591354] 4 218 11 29 5 [11, 15] = some (5, 5402, 7, 13, 5, [7, 11]) := by
  decide +kernel

theorem step_7427_5 : step 5 [2015584, 2591354] 4 218 11 29 5 [11, 15] = some (5, 6698, 6, 4, 5, [6, 10]) := by
  decide +kernel

theorem shape_7427 : search 179 [2015584, 2591354] 4 218 11 29 5 9 [11, 15] =
    (((((search 178 [2015584, 2591354] 5 218 11 29 5 9 [11, 15] ++ search 178 [2015584, 2591354] 5 1514 10 28 5 9 [10, 14]) ++ search 178 [2015584, 2591354] 5 2810 9 25 5 9 [9, 13]) ++ search 178 [2015584, 2591354] 5 4106 8 20 5 9 [8, 12]) ++ search 178 [2015584, 2591354] 5 5402 7 13 5 9 [7, 11]) ++ search 178 [2015584, 2591354] 5 6698 6 4 5 9 [6, 10]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7427]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7427_0, step_7427_1, step_7427_2, step_7427_3, step_7427_4, step_7427_5]

theorem empty_7427 : search 179 [2015584, 2591354] 4 218 11 29 5 9 [11, 15] = [] := by
  rw [shape_7427]
  rw [leaf_7428, leaf_7429, leaf_7430, empty_7431, leaf_7463, leaf_7464]
  rfl
