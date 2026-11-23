import Conway.Z11Kernel
import Conway.Z11Kernel.L6237
import Conway.Z11Kernel.L6238
import Conway.Z11Kernel.E6239
import Conway.Z11Kernel.L6271
import Conway.Z11Kernel.L6272
import Conway.Z11Kernel.L6273

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6236 : rowOpen [2015584, 4063394] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_6236_0 : step 0 [2015584, 4063394] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_6236_1 : step 1 [2015584, 4063394] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 16]) := by
  decide +kernel

theorem step_6236_2 : step 2 [2015584, 4063394] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_6236_3 : step 3 [2015584, 4063394] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 12]) := by
  decide +kernel

theorem step_6236_4 : step 4 [2015584, 4063394] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 10]) := by
  decide +kernel

theorem step_6236_5 : step 5 [2015584, 4063394] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 8]) := by
  decide +kernel

theorem shape_6236 : search 180 [2015584, 4063394] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 4063394] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 4063394] 4 218 11 29 5 9 [11, 16]) ++ search 179 [2015584, 4063394] 4 434 10 26 5 9 [10, 14]) ++ search 179 [2015584, 4063394] 4 650 9 21 5 9 [9, 12]) ++ search 179 [2015584, 4063394] 4 866 8 14 5 9 [8, 10]) ++ search 179 [2015584, 4063394] 4 1082 7 5 5 9 [7, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6236]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6236_0, step_6236_1, step_6236_2, step_6236_3, step_6236_4, step_6236_5]

theorem empty_6236 : search 180 [2015584, 4063394] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_6236]
  rw [leaf_6237, leaf_6238, empty_6239, leaf_6271, leaf_6272, leaf_6273]
  rfl
