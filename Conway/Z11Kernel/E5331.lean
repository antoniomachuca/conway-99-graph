import Conway.Z11Kernel
import Conway.Z11Kernel.L5332
import Conway.Z11Kernel.L5333
import Conway.Z11Kernel.E5334
import Conway.Z11Kernel.L5359
import Conway.Z11Kernel.L5360
import Conway.Z11Kernel.L5361

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5331 : rowOpen [2015584, 2903474] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_5331_0 : step 0 [2015584, 2903474] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_5331_1 : step 1 [2015584, 2903474] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 16]) := by
  decide +kernel

theorem step_5331_2 : step 2 [2015584, 2903474] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_5331_3 : step 3 [2015584, 2903474] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 12]) := by
  decide +kernel

theorem step_5331_4 : step 4 [2015584, 2903474] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 10]) := by
  decide +kernel

theorem step_5331_5 : step 5 [2015584, 2903474] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 8]) := by
  decide +kernel

theorem shape_5331 : search 180 [2015584, 2903474] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 2903474] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 2903474] 4 218 11 29 5 9 [11, 16]) ++ search 179 [2015584, 2903474] 4 434 10 26 5 9 [10, 14]) ++ search 179 [2015584, 2903474] 4 650 9 21 5 9 [9, 12]) ++ search 179 [2015584, 2903474] 4 866 8 14 5 9 [8, 10]) ++ search 179 [2015584, 2903474] 4 1082 7 5 5 9 [7, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5331]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5331_0, step_5331_1, step_5331_2, step_5331_3, step_5331_4, step_5331_5]

theorem empty_5331 : search 180 [2015584, 2903474] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_5331]
  rw [leaf_5332, leaf_5333, empty_5334, leaf_5359, leaf_5360, leaf_5361]
  rfl
