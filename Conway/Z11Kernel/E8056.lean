import Conway.Z11Kernel
import Conway.Z11Kernel.L8057
import Conway.Z11Kernel.E8058
import Conway.Z11Kernel.L8081
import Conway.Z11Kernel.L8082

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8056 : rowOpen [2015584, 3479114] 5 2810 9 25 [9, 11] = true := by
  decide +kernel

theorem step_8056_0 : step 0 [2015584, 3479114] 5 2810 9 25 5 [9, 11] = some (6, 2810, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_8056_1 : step 1 [2015584, 3479114] 5 2810 9 25 5 [9, 11] = some (6, 10586, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_8056_2 : step 2 [2015584, 3479114] 5 2810 9 25 5 [9, 11] = some (6, 18362, 7, 21, 5, [7, 5]) := by
  decide +kernel

theorem step_8056_3 : step 3 [2015584, 3479114] 5 2810 9 25 5 [9, 11] = some (6, 26138, 6, 16, 5, [6, 2]) := by
  decide +kernel

theorem step_8056_4 : step 4 [2015584, 3479114] 5 2810 9 25 5 [9, 11] = none := by
  decide +kernel

theorem step_8056_5 : step 5 [2015584, 3479114] 5 2810 9 25 5 [9, 11] = none := by
  decide +kernel

theorem shape_8056 : search 178 [2015584, 3479114] 5 2810 9 25 5 9 [9, 11] =
    (((((search 177 [2015584, 3479114] 6 2810 9 25 5 9 [9, 11] ++ search 177 [2015584, 3479114] 6 10586 8 24 5 9 [8, 8]) ++ search 177 [2015584, 3479114] 6 18362 7 21 5 9 [7, 5]) ++ search 177 [2015584, 3479114] 6 26138 6 16 5 9 [6, 2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8056]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8056_0, step_8056_1, step_8056_2, step_8056_3, step_8056_4, step_8056_5]

theorem empty_8056 : search 178 [2015584, 3479114] 5 2810 9 25 5 9 [9, 11] = [] := by
  rw [shape_8056]
  rw [leaf_8057, empty_8058, leaf_8081, leaf_8082]
  rfl
