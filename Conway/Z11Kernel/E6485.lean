import Conway.Z11Kernel
import Conway.Z11Kernel.L6486
import Conway.Z11Kernel.E6487
import Conway.Z11Kernel.L6506

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6485 : rowOpen [2015584, 3519074] 6 17282 7 21 [7, 7] = true := by
  decide +kernel

theorem step_6485_0 : step 0 [2015584, 3519074] 6 17282 7 21 5 [7, 7] = some (7, 17282, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_6485_1 : step 1 [2015584, 3519074] 6 17282 7 21 5 [7, 7] = some (7, 63938, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_6485_2 : step 2 [2015584, 3519074] 6 17282 7 21 5 [7, 7] = some (7, 110594, 5, 17, 5, [5, 1]) := by
  decide +kernel

theorem step_6485_3 : step 3 [2015584, 3519074] 6 17282 7 21 5 [7, 7] = none := by
  decide +kernel

theorem step_6485_4 : step 4 [2015584, 3519074] 6 17282 7 21 5 [7, 7] = none := by
  decide +kernel

theorem step_6485_5 : step 5 [2015584, 3519074] 6 17282 7 21 5 [7, 7] = none := by
  decide +kernel

theorem shape_6485 : search 177 [2015584, 3519074] 6 17282 7 21 5 9 [7, 7] =
    (((((search 176 [2015584, 3519074] 7 17282 7 21 5 9 [7, 7] ++ search 176 [2015584, 3519074] 7 63938 6 20 5 9 [6, 4]) ++ search 176 [2015584, 3519074] 7 110594 5 17 5 9 [5, 1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6485]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6485_0, step_6485_1, step_6485_2, step_6485_3, step_6485_4, step_6485_5]

theorem empty_6485 : search 177 [2015584, 3519074] 6 17282 7 21 5 9 [7, 7] = [] := by
  rw [shape_6485]
  rw [leaf_6486, empty_6487, leaf_6506]
  rfl
