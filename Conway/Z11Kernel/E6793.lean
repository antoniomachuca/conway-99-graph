import Conway.Z11Kernel
import Conway.Z11Kernel.L6794
import Conway.Z11Kernel.L6795
import Conway.Z11Kernel.E6796
import Conway.Z11Kernel.L6824
import Conway.Z11Kernel.L6825
import Conway.Z11Kernel.L6826

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6793 : rowOpen [2015584, 2346194] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_6793_0 : step 0 [2015584, 2346194] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_6793_1 : step 1 [2015584, 2346194] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 16]) := by
  decide +kernel

theorem step_6793_2 : step 2 [2015584, 2346194] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_6793_3 : step 3 [2015584, 2346194] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 12]) := by
  decide +kernel

theorem step_6793_4 : step 4 [2015584, 2346194] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 10]) := by
  decide +kernel

theorem step_6793_5 : step 5 [2015584, 2346194] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 8]) := by
  decide +kernel

theorem shape_6793 : search 180 [2015584, 2346194] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 2346194] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 2346194] 4 218 11 29 5 9 [11, 16]) ++ search 179 [2015584, 2346194] 4 434 10 26 5 9 [10, 14]) ++ search 179 [2015584, 2346194] 4 650 9 21 5 9 [9, 12]) ++ search 179 [2015584, 2346194] 4 866 8 14 5 9 [8, 10]) ++ search 179 [2015584, 2346194] 4 1082 7 5 5 9 [7, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6793]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6793_0, step_6793_1, step_6793_2, step_6793_3, step_6793_4, step_6793_5]

theorem empty_6793 : search 180 [2015584, 2346194] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_6793]
  rw [leaf_6794, leaf_6795, empty_6796, leaf_6824, leaf_6825, leaf_6826]
  rfl
