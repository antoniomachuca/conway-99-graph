import Conway.Z11Kernel
import Conway.Z11Kernel.L4509
import Conway.Z11Kernel.L4510
import Conway.Z11Kernel.L4511
import Conway.Z11Kernel.L4512
import Conway.Z11Kernel.L4513

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4508 : rowOpen [2015584, 7381154] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_4508_0 : step 0 [2015584, 7381154] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_4508_1 : step 1 [2015584, 7381154] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 16]) := by
  decide +kernel

theorem step_4508_2 : step 2 [2015584, 7381154] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 14]) := by
  decide +kernel

theorem step_4508_3 : step 3 [2015584, 7381154] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 12]) := by
  decide +kernel

theorem step_4508_4 : step 4 [2015584, 7381154] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 10]) := by
  decide +kernel

theorem step_4508_5 : step 5 [2015584, 7381154] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_4508 : search 180 [2015584, 7381154] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 7381154] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 7381154] 4 290 9 23 5 9 [7, 16]) ++ search 179 [2015584, 7381154] 4 506 8 20 5 9 [6, 14]) ++ search 179 [2015584, 7381154] 4 722 7 15 5 9 [5, 12]) ++ search 179 [2015584, 7381154] 4 938 6 8 5 9 [4, 10]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4508]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4508_0, step_4508_1, step_4508_2, step_4508_3, step_4508_4, step_4508_5]

theorem empty_4508 : search 180 [2015584, 7381154] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_4508]
  rw [leaf_4509, leaf_4510, leaf_4511, leaf_4512, leaf_4513]
  rfl
