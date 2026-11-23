import Conway.Z11Kernel
import Conway.Z11Kernel.L5373
import Conway.Z11Kernel.L5374
import Conway.Z11Kernel.E5375
import Conway.Z11Kernel.L5406
import Conway.Z11Kernel.L5407
import Conway.Z11Kernel.L5408

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5372 : rowOpen [2015584, 3836594] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_5372_0 : step 0 [2015584, 3836594] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_5372_1 : step 1 [2015584, 3836594] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 16]) := by
  decide +kernel

theorem step_5372_2 : step 2 [2015584, 3836594] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_5372_3 : step 3 [2015584, 3836594] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 12]) := by
  decide +kernel

theorem step_5372_4 : step 4 [2015584, 3836594] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 10]) := by
  decide +kernel

theorem step_5372_5 : step 5 [2015584, 3836594] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 8]) := by
  decide +kernel

theorem shape_5372 : search 180 [2015584, 3836594] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 3836594] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 3836594] 4 218 11 29 5 9 [11, 16]) ++ search 179 [2015584, 3836594] 4 434 10 26 5 9 [10, 14]) ++ search 179 [2015584, 3836594] 4 650 9 21 5 9 [9, 12]) ++ search 179 [2015584, 3836594] 4 866 8 14 5 9 [8, 10]) ++ search 179 [2015584, 3836594] 4 1082 7 5 5 9 [7, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5372]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5372_0, step_5372_1, step_5372_2, step_5372_3, step_5372_4, step_5372_5]

theorem empty_5372 : search 180 [2015584, 3836594] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_5372]
  rw [leaf_5373, leaf_5374, empty_5375, leaf_5406, leaf_5407, leaf_5408]
  rfl
