import Conway.Z11Kernel
import Conway.Z11Kernel.L2788
import Conway.Z11Kernel.L2789
import Conway.Z11Kernel.L2790
import Conway.Z11Kernel.E2791
import Conway.Z11Kernel.L2819
import Conway.Z11Kernel.L2820

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2787 : rowOpen [2015584, 4122794] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_2787_0 : step 0 [2015584, 4122794] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_2787_1 : step 1 [2015584, 4122794] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 17]) := by
  decide +kernel

theorem step_2787_2 : step 2 [2015584, 4122794] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 16]) := by
  decide +kernel

theorem step_2787_3 : step 3 [2015584, 4122794] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_2787_4 : step 4 [2015584, 4122794] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 14]) := by
  decide +kernel

theorem step_2787_5 : step 5 [2015584, 4122794] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 13]) := by
  decide +kernel

theorem shape_2787 : search 180 [2015584, 4122794] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 4122794] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 4122794] 4 218 11 29 5 9 [11, 17]) ++ search 179 [2015584, 4122794] 4 434 10 26 5 9 [10, 16]) ++ search 179 [2015584, 4122794] 4 650 9 21 5 9 [9, 15]) ++ search 179 [2015584, 4122794] 4 866 8 14 5 9 [8, 14]) ++ search 179 [2015584, 4122794] 4 1082 7 5 5 9 [7, 13]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2787]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2787_0, step_2787_1, step_2787_2, step_2787_3, step_2787_4, step_2787_5]

theorem empty_2787 : search 180 [2015584, 4122794] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_2787]
  rw [leaf_2788, leaf_2789, leaf_2790, empty_2791, leaf_2819, leaf_2820]
  rfl
