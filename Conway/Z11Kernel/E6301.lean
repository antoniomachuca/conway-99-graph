import Conway.Z11Kernel
import Conway.Z11Kernel.L6302
import Conway.Z11Kernel.L6303
import Conway.Z11Kernel.L6304
import Conway.Z11Kernel.L6305
import Conway.Z11Kernel.E6306

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6301 : rowOpen [2015584, 5618594] 6 17282 7 21 [7, 7] = true := by
  decide +kernel

theorem step_6301_0 : step 0 [2015584, 5618594] 6 17282 7 21 5 [7, 7] = some (7, 17282, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_6301_1 : step 1 [2015584, 5618594] 6 17282 7 21 5 [7, 7] = some (7, 63938, 6, 20, 5, [6, 7]) := by
  decide +kernel

theorem step_6301_2 : step 2 [2015584, 5618594] 6 17282 7 21 5 [7, 7] = some (7, 110594, 5, 17, 5, [5, 7]) := by
  decide +kernel

theorem step_6301_3 : step 3 [2015584, 5618594] 6 17282 7 21 5 [7, 7] = some (7, 157250, 4, 12, 5, [4, 7]) := by
  decide +kernel

theorem step_6301_4 : step 4 [2015584, 5618594] 6 17282 7 21 5 [7, 7] = some (7, 203906, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_6301_5 : step 5 [2015584, 5618594] 6 17282 7 21 5 [7, 7] = none := by
  decide +kernel

theorem shape_6301 : search 177 [2015584, 5618594] 6 17282 7 21 5 9 [7, 7] =
    (((((search 176 [2015584, 5618594] 7 17282 7 21 5 9 [7, 7] ++ search 176 [2015584, 5618594] 7 63938 6 20 5 9 [6, 7]) ++ search 176 [2015584, 5618594] 7 110594 5 17 5 9 [5, 7]) ++ search 176 [2015584, 5618594] 7 157250 4 12 5 9 [4, 7]) ++ search 176 [2015584, 5618594] 7 203906 3 5 5 9 [3, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6301]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6301_0, step_6301_1, step_6301_2, step_6301_3, step_6301_4, step_6301_5]

theorem empty_6301 : search 177 [2015584, 5618594] 6 17282 7 21 5 9 [7, 7] = [] := by
  rw [shape_6301]
  rw [leaf_6302, leaf_6303, leaf_6304, leaf_6305, empty_6306]
  rfl
