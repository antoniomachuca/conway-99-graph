import Conway.Z11Kernel
import Conway.Z11Kernel.L6051
import Conway.Z11Kernel.L6052
import Conway.Z11Kernel.E6053
import Conway.Z11Kernel.L6080
import Conway.Z11Kernel.L6081
import Conway.Z11Kernel.L6082

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6050 : rowOpen [2015584, 2320274] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_6050_0 : step 0 [2015584, 2320274] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_6050_1 : step 1 [2015584, 2320274] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 16]) := by
  decide +kernel

theorem step_6050_2 : step 2 [2015584, 2320274] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_6050_3 : step 3 [2015584, 2320274] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 12]) := by
  decide +kernel

theorem step_6050_4 : step 4 [2015584, 2320274] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 10]) := by
  decide +kernel

theorem step_6050_5 : step 5 [2015584, 2320274] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 8]) := by
  decide +kernel

theorem shape_6050 : search 180 [2015584, 2320274] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 2320274] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 2320274] 4 218 11 29 5 9 [11, 16]) ++ search 179 [2015584, 2320274] 4 434 10 26 5 9 [10, 14]) ++ search 179 [2015584, 2320274] 4 650 9 21 5 9 [9, 12]) ++ search 179 [2015584, 2320274] 4 866 8 14 5 9 [8, 10]) ++ search 179 [2015584, 2320274] 4 1082 7 5 5 9 [7, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6050]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6050_0, step_6050_1, step_6050_2, step_6050_3, step_6050_4, step_6050_5]

theorem empty_6050 : search 180 [2015584, 2320274] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_6050]
  rw [leaf_6051, leaf_6052, empty_6053, leaf_6080, leaf_6081, leaf_6082]
  rfl
