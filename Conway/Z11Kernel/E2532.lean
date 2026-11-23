import Conway.Z11Kernel
import Conway.Z11Kernel.L2533
import Conway.Z11Kernel.L2534
import Conway.Z11Kernel.L2535
import Conway.Z11Kernel.L2536
import Conway.Z11Kernel.L2537

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2532 : rowOpen [2015584, 4084994] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_2532_0 : step 0 [2015584, 4084994] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_2532_1 : step 1 [2015584, 4084994] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 18]) := by
  decide +kernel

theorem step_2532_2 : step 2 [2015584, 4084994] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 18]) := by
  decide +kernel

theorem step_2532_3 : step 3 [2015584, 4084994] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 18]) := by
  decide +kernel

theorem step_2532_4 : step 4 [2015584, 4084994] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 18]) := by
  decide +kernel

theorem step_2532_5 : step 5 [2015584, 4084994] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_2532 : search 180 [2015584, 4084994] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 4084994] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 4084994] 4 290 9 23 5 9 [7, 18]) ++ search 179 [2015584, 4084994] 4 506 8 20 5 9 [6, 18]) ++ search 179 [2015584, 4084994] 4 722 7 15 5 9 [5, 18]) ++ search 179 [2015584, 4084994] 4 938 6 8 5 9 [4, 18]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2532]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2532_0, step_2532_1, step_2532_2, step_2532_3, step_2532_4, step_2532_5]

theorem empty_2532 : search 180 [2015584, 4084994] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_2532]
  rw [leaf_2533, leaf_2534, leaf_2535, leaf_2536, leaf_2537]
  rfl
