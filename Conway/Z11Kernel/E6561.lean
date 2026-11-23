import Conway.Z11Kernel
import Conway.Z11Kernel.L6562
import Conway.Z11Kernel.E6563
import Conway.Z11Kernel.L6585
import Conway.Z11Kernel.L6586

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6561 : rowOpen [2015584, 3946754] 5 1730 9 25 [9, 11] = true := by
  decide +kernel

theorem step_6561_0 : step 0 [2015584, 3946754] 5 1730 9 25 5 [9, 11] = some (6, 1730, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_6561_1 : step 1 [2015584, 3946754] 5 1730 9 25 5 [9, 11] = some (6, 9506, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_6561_2 : step 2 [2015584, 3946754] 5 1730 9 25 5 [9, 11] = some (6, 17282, 7, 21, 5, [7, 5]) := by
  decide +kernel

theorem step_6561_3 : step 3 [2015584, 3946754] 5 1730 9 25 5 [9, 11] = some (6, 25058, 6, 16, 5, [6, 2]) := by
  decide +kernel

theorem step_6561_4 : step 4 [2015584, 3946754] 5 1730 9 25 5 [9, 11] = none := by
  decide +kernel

theorem step_6561_5 : step 5 [2015584, 3946754] 5 1730 9 25 5 [9, 11] = none := by
  decide +kernel

theorem shape_6561 : search 178 [2015584, 3946754] 5 1730 9 25 5 9 [9, 11] =
    (((((search 177 [2015584, 3946754] 6 1730 9 25 5 9 [9, 11] ++ search 177 [2015584, 3946754] 6 9506 8 24 5 9 [8, 8]) ++ search 177 [2015584, 3946754] 6 17282 7 21 5 9 [7, 5]) ++ search 177 [2015584, 3946754] 6 25058 6 16 5 9 [6, 2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6561]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6561_0, step_6561_1, step_6561_2, step_6561_3, step_6561_4, step_6561_5]

theorem empty_6561 : search 178 [2015584, 3946754] 5 1730 9 25 5 9 [9, 11] = [] := by
  rw [shape_6561]
  rw [leaf_6562, empty_6563, leaf_6585, leaf_6586]
  rfl
