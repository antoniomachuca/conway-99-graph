import Conway.Z11Kernel
import Conway.Z11Kernel.L4618
import Conway.Z11Kernel.E4619
import Conway.Z11Kernel.E4708
import Conway.Z11Kernel.L4794
import Conway.Z11Kernel.E4795

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4617 : rowOpen [2015584] 6 17282 7 21 [7] = true := by
  decide +kernel

theorem step_4617_0 : step 0 [2015584] 6 17282 7 21 5 [7] = some (7, 17282, 7, 21, 5, [7]) := by
  decide +kernel

theorem step_4617_1 : step 1 [2015584] 6 17282 7 21 5 [7] = some (7, 63938, 6, 20, 5, [6]) := by
  decide +kernel

theorem step_4617_2 : step 2 [2015584] 6 17282 7 21 5 [7] = some (7, 110594, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_4617_3 : step 3 [2015584] 6 17282 7 21 5 [7] = some (7, 157250, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_4617_4 : step 4 [2015584] 6 17282 7 21 5 [7] = some (7, 203906, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_4617_5 : step 5 [2015584] 6 17282 7 21 5 [7] = none := by
  decide +kernel

theorem shape_4617 : search 185 [2015584] 6 17282 7 21 5 9 [7] =
    (((((search 184 [2015584] 7 17282 7 21 5 9 [7] ++ search 184 [2015584] 7 63938 6 20 5 9 [6]) ++ search 184 [2015584] 7 110594 5 17 5 9 [5]) ++ search 184 [2015584] 7 157250 4 12 5 9 [4]) ++ search 184 [2015584] 7 203906 3 5 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4617]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4617_0, step_4617_1, step_4617_2, step_4617_3, step_4617_4, step_4617_5]

theorem empty_4617 : search 185 [2015584] 6 17282 7 21 5 9 [7] = [] := by
  rw [shape_4617]
  rw [leaf_4618, empty_4619, empty_4708, leaf_4794, empty_4795]
  rfl
