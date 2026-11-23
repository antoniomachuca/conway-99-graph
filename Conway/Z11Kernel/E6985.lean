import Conway.Z11Kernel
import Conway.Z11Kernel.L6986
import Conway.Z11Kernel.E6987
import Conway.Z11Kernel.L7016
import Conway.Z11Kernel.L7017
import Conway.Z11Kernel.L7018
import Conway.Z11Kernel.L7019

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6985 : rowOpen [2015584, 5708234] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_6985_0 : step 0 [2015584, 5708234] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_6985_1 : step 1 [2015584, 5708234] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_6985_2 : step 2 [2015584, 5708234] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 12]) := by
  decide +kernel

theorem step_6985_3 : step 3 [2015584, 5708234] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 9]) := by
  decide +kernel

theorem step_6985_4 : step 4 [2015584, 5708234] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 6]) := by
  decide +kernel

theorem step_6985_5 : step 5 [2015584, 5708234] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 3]) := by
  decide +kernel

theorem shape_6985 : search 180 [2015584, 5708234] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 5708234] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 5708234] 4 218 11 29 5 9 [11, 15]) ++ search 179 [2015584, 5708234] 4 434 10 26 5 9 [10, 12]) ++ search 179 [2015584, 5708234] 4 650 9 21 5 9 [9, 9]) ++ search 179 [2015584, 5708234] 4 866 8 14 5 9 [8, 6]) ++ search 179 [2015584, 5708234] 4 1082 7 5 5 9 [7, 3]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6985]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6985_0, step_6985_1, step_6985_2, step_6985_3, step_6985_4, step_6985_5]

theorem empty_6985 : search 180 [2015584, 5708234] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_6985]
  rw [leaf_6986, empty_6987, leaf_7016, leaf_7017, leaf_7018, leaf_7019]
  rfl
