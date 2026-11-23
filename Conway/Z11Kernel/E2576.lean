import Conway.Z11Kernel
import Conway.Z11Kernel.L2577
import Conway.Z11Kernel.L2578
import Conway.Z11Kernel.L2579
import Conway.Z11Kernel.L2580
import Conway.Z11Kernel.L2581
import Conway.Z11Kernel.L2582

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2576 : rowOpen [2015584, 4311794] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_2576_0 : step 0 [2015584, 4311794] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_2576_1 : step 1 [2015584, 4311794] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 18]) := by
  decide +kernel

theorem step_2576_2 : step 2 [2015584, 4311794] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 18]) := by
  decide +kernel

theorem step_2576_3 : step 3 [2015584, 4311794] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 18]) := by
  decide +kernel

theorem step_2576_4 : step 4 [2015584, 4311794] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 18]) := by
  decide +kernel

theorem step_2576_5 : step 5 [2015584, 4311794] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 18]) := by
  decide +kernel

theorem shape_2576 : search 180 [2015584, 4311794] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 4311794] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 4311794] 4 218 11 29 5 9 [11, 18]) ++ search 179 [2015584, 4311794] 4 434 10 26 5 9 [10, 18]) ++ search 179 [2015584, 4311794] 4 650 9 21 5 9 [9, 18]) ++ search 179 [2015584, 4311794] 4 866 8 14 5 9 [8, 18]) ++ search 179 [2015584, 4311794] 4 1082 7 5 5 9 [7, 18]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2576]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2576_0, step_2576_1, step_2576_2, step_2576_3, step_2576_4, step_2576_5]

theorem empty_2576 : search 180 [2015584, 4311794] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_2576]
  rw [leaf_2577, leaf_2578, leaf_2579, leaf_2580, leaf_2581, leaf_2582]
  rfl
