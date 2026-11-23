import Conway.Z11Kernel
import Conway.Z11Kernel.L3922
import Conway.Z11Kernel.L3923
import Conway.Z11Kernel.L3924
import Conway.Z11Kernel.E3925
import Conway.Z11Kernel.L3963
import Conway.Z11Kernel.L3964

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3921 : rowOpen [2015584, 2126954] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_3921_0 : step 0 [2015584, 2126954] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_3921_1 : step 1 [2015584, 2126954] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 17]) := by
  decide +kernel

theorem step_3921_2 : step 2 [2015584, 2126954] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 16]) := by
  decide +kernel

theorem step_3921_3 : step 3 [2015584, 2126954] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_3921_4 : step 4 [2015584, 2126954] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 14]) := by
  decide +kernel

theorem step_3921_5 : step 5 [2015584, 2126954] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 13]) := by
  decide +kernel

theorem shape_3921 : search 180 [2015584, 2126954] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 2126954] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 2126954] 4 218 11 29 5 9 [11, 17]) ++ search 179 [2015584, 2126954] 4 434 10 26 5 9 [10, 16]) ++ search 179 [2015584, 2126954] 4 650 9 21 5 9 [9, 15]) ++ search 179 [2015584, 2126954] 4 866 8 14 5 9 [8, 14]) ++ search 179 [2015584, 2126954] 4 1082 7 5 5 9 [7, 13]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3921]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3921_0, step_3921_1, step_3921_2, step_3921_3, step_3921_4, step_3921_5]

theorem empty_3921 : search 180 [2015584, 2126954] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_3921]
  rw [leaf_3922, leaf_3923, leaf_3924, empty_3925, leaf_3963, leaf_3964]
  rfl
