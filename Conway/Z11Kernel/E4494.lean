import Conway.Z11Kernel
import Conway.Z11Kernel.L4495
import Conway.Z11Kernel.L4496
import Conway.Z11Kernel.L4497
import Conway.Z11Kernel.E4498
import Conway.Z11Kernel.L4502

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4494 : rowOpen [2015584, 7381154] 5 4322 7 17 [7, 11] = true := by
  decide +kernel

theorem step_4494_0 : step 0 [2015584, 7381154] 5 4322 7 17 5 [7, 11] = some (6, 4322, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_4494_1 : step 1 [2015584, 7381154] 5 4322 7 17 5 [7, 11] = some (6, 12098, 6, 16, 5, [6, 10]) := by
  decide +kernel

theorem step_4494_2 : step 2 [2015584, 7381154] 5 4322 7 17 5 [7, 11] = some (6, 19874, 5, 13, 5, [5, 9]) := by
  decide +kernel

theorem step_4494_3 : step 3 [2015584, 7381154] 5 4322 7 17 5 [7, 11] = some (6, 27650, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_4494_4 : step 4 [2015584, 7381154] 5 4322 7 17 5 [7, 11] = some (6, 35426, 3, 1, 5, [3, 7]) := by
  decide +kernel

theorem step_4494_5 : step 5 [2015584, 7381154] 5 4322 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_4494 : search 178 [2015584, 7381154] 5 4322 7 17 5 9 [7, 11] =
    (((((search 177 [2015584, 7381154] 6 4322 7 17 5 9 [7, 11] ++ search 177 [2015584, 7381154] 6 12098 6 16 5 9 [6, 10]) ++ search 177 [2015584, 7381154] 6 19874 5 13 5 9 [5, 9]) ++ search 177 [2015584, 7381154] 6 27650 4 8 5 9 [4, 8]) ++ search 177 [2015584, 7381154] 6 35426 3 1 5 9 [3, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4494]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4494_0, step_4494_1, step_4494_2, step_4494_3, step_4494_4, step_4494_5]

theorem empty_4494 : search 178 [2015584, 7381154] 5 4322 7 17 5 9 [7, 11] = [] := by
  rw [shape_4494]
  rw [leaf_4495, leaf_4496, leaf_4497, empty_4498, leaf_4502]
  rfl
