import Conway.Z11Kernel
import Conway.Z11Kernel.L6557
import Conway.Z11Kernel.L6558
import Conway.Z11Kernel.E6559
import Conway.Z11Kernel.L6590
import Conway.Z11Kernel.L6591
import Conway.Z11Kernel.L6592

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6556 : rowOpen [2015584, 3946754] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_6556_0 : step 0 [2015584, 3946754] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_6556_1 : step 1 [2015584, 3946754] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 16]) := by
  decide +kernel

theorem step_6556_2 : step 2 [2015584, 3946754] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_6556_3 : step 3 [2015584, 3946754] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 12]) := by
  decide +kernel

theorem step_6556_4 : step 4 [2015584, 3946754] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 10]) := by
  decide +kernel

theorem step_6556_5 : step 5 [2015584, 3946754] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 8]) := by
  decide +kernel

theorem shape_6556 : search 180 [2015584, 3946754] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 3946754] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 3946754] 4 218 11 29 5 9 [11, 16]) ++ search 179 [2015584, 3946754] 4 434 10 26 5 9 [10, 14]) ++ search 179 [2015584, 3946754] 4 650 9 21 5 9 [9, 12]) ++ search 179 [2015584, 3946754] 4 866 8 14 5 9 [8, 10]) ++ search 179 [2015584, 3946754] 4 1082 7 5 5 9 [7, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6556]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6556_0, step_6556_1, step_6556_2, step_6556_3, step_6556_4, step_6556_5]

theorem empty_6556 : search 180 [2015584, 3946754] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_6556]
  rw [leaf_6557, leaf_6558, empty_6559, leaf_6590, leaf_6591, leaf_6592]
  rfl
