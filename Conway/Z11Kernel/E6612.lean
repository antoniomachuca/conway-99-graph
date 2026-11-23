import Conway.Z11Kernel
import Conway.Z11Kernel.L6613
import Conway.Z11Kernel.E6614
import Conway.Z11Kernel.L6638
import Conway.Z11Kernel.L6639

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6612 : rowOpen [2015584, 3480194] 5 1730 9 25 [9, 11] = true := by
  decide +kernel

theorem step_6612_0 : step 0 [2015584, 3480194] 5 1730 9 25 5 [9, 11] = some (6, 1730, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_6612_1 : step 1 [2015584, 3480194] 5 1730 9 25 5 [9, 11] = some (6, 9506, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_6612_2 : step 2 [2015584, 3480194] 5 1730 9 25 5 [9, 11] = some (6, 17282, 7, 21, 5, [7, 5]) := by
  decide +kernel

theorem step_6612_3 : step 3 [2015584, 3480194] 5 1730 9 25 5 [9, 11] = some (6, 25058, 6, 16, 5, [6, 2]) := by
  decide +kernel

theorem step_6612_4 : step 4 [2015584, 3480194] 5 1730 9 25 5 [9, 11] = none := by
  decide +kernel

theorem step_6612_5 : step 5 [2015584, 3480194] 5 1730 9 25 5 [9, 11] = none := by
  decide +kernel

theorem shape_6612 : search 178 [2015584, 3480194] 5 1730 9 25 5 9 [9, 11] =
    (((((search 177 [2015584, 3480194] 6 1730 9 25 5 9 [9, 11] ++ search 177 [2015584, 3480194] 6 9506 8 24 5 9 [8, 8]) ++ search 177 [2015584, 3480194] 6 17282 7 21 5 9 [7, 5]) ++ search 177 [2015584, 3480194] 6 25058 6 16 5 9 [6, 2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6612]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6612_0, step_6612_1, step_6612_2, step_6612_3, step_6612_4, step_6612_5]

theorem empty_6612 : search 178 [2015584, 3480194] 5 1730 9 25 5 9 [9, 11] = [] := by
  rw [shape_6612]
  rw [leaf_6613, empty_6614, leaf_6638, leaf_6639]
  rfl
