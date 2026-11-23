import Conway.Z11Kernel
import Conway.Z11Kernel.L4709
import Conway.Z11Kernel.E4710
import Conway.Z11Kernel.L4755
import Conway.Z11Kernel.L4756
import Conway.Z11Kernel.E4757

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4708 : rowOpen [2015584] 7 110594 5 17 [5] = true := by
  decide +kernel

theorem step_4708_0 : step 0 [2015584] 7 110594 5 17 5 [5] = some (8, 110594, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_4708_1 : step 1 [2015584] 7 110594 5 17 5 [5] = some (8, 390530, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_4708_2 : step 2 [2015584] 7 110594 5 17 5 [5] = some (8, 670466, 3, 13, 5, [3]) := by
  decide +kernel

theorem step_4708_3 : step 3 [2015584] 7 110594 5 17 5 [5] = some (8, 950402, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_4708_4 : step 4 [2015584] 7 110594 5 17 5 [5] = some (8, 1230338, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_4708_5 : step 5 [2015584] 7 110594 5 17 5 [5] = none := by
  decide +kernel

theorem shape_4708 : search 184 [2015584] 7 110594 5 17 5 9 [5] =
    (((((search 183 [2015584] 8 110594 5 17 5 9 [5] ++ search 183 [2015584] 8 390530 4 16 5 9 [4]) ++ search 183 [2015584] 8 670466 3 13 5 9 [3]) ++ search 183 [2015584] 8 950402 2 8 5 9 [2]) ++ search 183 [2015584] 8 1230338 1 1 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4708]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4708_0, step_4708_1, step_4708_2, step_4708_3, step_4708_4, step_4708_5]

theorem empty_4708 : search 184 [2015584] 7 110594 5 17 5 9 [5] = [] := by
  rw [shape_4708]
  rw [leaf_4709, empty_4710, leaf_4755, leaf_4756, empty_4757]
  rfl
