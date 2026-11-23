import Conway.Z11Kernel
import Conway.Z11Kernel.L2526
import Conway.Z11Kernel.L2527
import Conway.Z11Kernel.L2528
import Conway.Z11Kernel.L2529
import Conway.Z11Kernel.L2530
import Conway.Z11Kernel.L2531

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2525 : rowOpen [2015584, 4084994] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_2525_0 : step 0 [2015584, 4084994] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_2525_1 : step 1 [2015584, 4084994] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 18]) := by
  decide +kernel

theorem step_2525_2 : step 2 [2015584, 4084994] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 18]) := by
  decide +kernel

theorem step_2525_3 : step 3 [2015584, 4084994] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 18]) := by
  decide +kernel

theorem step_2525_4 : step 4 [2015584, 4084994] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 18]) := by
  decide +kernel

theorem step_2525_5 : step 5 [2015584, 4084994] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 18]) := by
  decide +kernel

theorem shape_2525 : search 180 [2015584, 4084994] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 4084994] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 4084994] 4 218 11 29 5 9 [11, 18]) ++ search 179 [2015584, 4084994] 4 434 10 26 5 9 [10, 18]) ++ search 179 [2015584, 4084994] 4 650 9 21 5 9 [9, 18]) ++ search 179 [2015584, 4084994] 4 866 8 14 5 9 [8, 18]) ++ search 179 [2015584, 4084994] 4 1082 7 5 5 9 [7, 18]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2525]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2525_0, step_2525_1, step_2525_2, step_2525_3, step_2525_4, step_2525_5]

theorem empty_2525 : search 180 [2015584, 4084994] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_2525]
  rw [leaf_2526, leaf_2527, leaf_2528, leaf_2529, leaf_2530, leaf_2531]
  rfl
