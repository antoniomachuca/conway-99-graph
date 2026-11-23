import Conway.Z11Kernel
import Conway.Z11Kernel.L4499
import Conway.Z11Kernel.L4500
import Conway.Z11Kernel.L4501

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4498 : rowOpen [2015584, 7381154] 6 27650 4 8 [4, 8] = true := by
  decide +kernel

theorem step_4498_0 : step 0 [2015584, 7381154] 6 27650 4 8 5 [4, 8] = some (7, 27650, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_4498_1 : step 1 [2015584, 7381154] 6 27650 4 8 5 [4, 8] = some (7, 74306, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_4498_2 : step 2 [2015584, 7381154] 6 27650 4 8 5 [4, 8] = some (7, 120962, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4498_3 : step 3 [2015584, 7381154] 6 27650 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_4498_4 : step 4 [2015584, 7381154] 6 27650 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_4498_5 : step 5 [2015584, 7381154] 6 27650 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_4498 : search 177 [2015584, 7381154] 6 27650 4 8 5 9 [4, 8] =
    (((((search 176 [2015584, 7381154] 7 27650 4 8 5 9 [4, 8] ++ search 176 [2015584, 7381154] 7 74306 3 7 5 9 [3, 6]) ++ search 176 [2015584, 7381154] 7 120962 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4498]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4498_0, step_4498_1, step_4498_2, step_4498_3, step_4498_4, step_4498_5]

theorem empty_4498 : search 177 [2015584, 7381154] 6 27650 4 8 5 9 [4, 8] = [] := by
  rw [shape_4498]
  rw [leaf_4499, leaf_4500, leaf_4501]
  rfl
