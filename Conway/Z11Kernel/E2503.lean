import Conway.Z11Kernel
import Conway.Z11Kernel.L2504
import Conway.Z11Kernel.L2505
import Conway.Z11Kernel.L2506
import Conway.Z11Kernel.L2507
import Conway.Z11Kernel.L2508
import Conway.Z11Kernel.L2509

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2503 : rowOpen [2015584, 4318274] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_2503_0 : step 0 [2015584, 4318274] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_2503_1 : step 1 [2015584, 4318274] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 18]) := by
  decide +kernel

theorem step_2503_2 : step 2 [2015584, 4318274] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 18]) := by
  decide +kernel

theorem step_2503_3 : step 3 [2015584, 4318274] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 18]) := by
  decide +kernel

theorem step_2503_4 : step 4 [2015584, 4318274] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 18]) := by
  decide +kernel

theorem step_2503_5 : step 5 [2015584, 4318274] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 18]) := by
  decide +kernel

theorem shape_2503 : search 180 [2015584, 4318274] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 4318274] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 4318274] 4 218 11 29 5 9 [11, 18]) ++ search 179 [2015584, 4318274] 4 434 10 26 5 9 [10, 18]) ++ search 179 [2015584, 4318274] 4 650 9 21 5 9 [9, 18]) ++ search 179 [2015584, 4318274] 4 866 8 14 5 9 [8, 18]) ++ search 179 [2015584, 4318274] 4 1082 7 5 5 9 [7, 18]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2503]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2503_0, step_2503_1, step_2503_2, step_2503_3, step_2503_4, step_2503_5]

theorem empty_2503 : search 180 [2015584, 4318274] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_2503]
  rw [leaf_2504, leaf_2505, leaf_2506, leaf_2507, leaf_2508, leaf_2509]
  rfl
