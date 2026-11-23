import Conway.Z11Kernel
import Conway.Z11Kernel.L8320
import Conway.Z11Kernel.E8321
import Conway.Z11Kernel.L8360
import Conway.Z11Kernel.L8361
import Conway.Z11Kernel.L8362
import Conway.Z11Kernel.L8363

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8319 : rowOpen [2015584, 2111834] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_8319_0 : step 0 [2015584, 2111834] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_8319_1 : step 1 [2015584, 2111834] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_8319_2 : step 2 [2015584, 2111834] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 12]) := by
  decide +kernel

theorem step_8319_3 : step 3 [2015584, 2111834] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 9]) := by
  decide +kernel

theorem step_8319_4 : step 4 [2015584, 2111834] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 6]) := by
  decide +kernel

theorem step_8319_5 : step 5 [2015584, 2111834] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 3]) := by
  decide +kernel

theorem shape_8319 : search 180 [2015584, 2111834] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 2111834] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 2111834] 4 218 11 29 5 9 [11, 15]) ++ search 179 [2015584, 2111834] 4 434 10 26 5 9 [10, 12]) ++ search 179 [2015584, 2111834] 4 650 9 21 5 9 [9, 9]) ++ search 179 [2015584, 2111834] 4 866 8 14 5 9 [8, 6]) ++ search 179 [2015584, 2111834] 4 1082 7 5 5 9 [7, 3]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8319]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8319_0, step_8319_1, step_8319_2, step_8319_3, step_8319_4, step_8319_5]

theorem empty_8319 : search 180 [2015584, 2111834] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_8319]
  rw [leaf_8320, empty_8321, leaf_8360, leaf_8361, leaf_8362, leaf_8363]
  rfl
