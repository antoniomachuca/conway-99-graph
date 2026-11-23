import Conway.Z11Kernel
import Conway.Z11Kernel.L1406
import Conway.Z11Kernel.E1407
import Conway.Z11Kernel.L1413
import Conway.Z11Kernel.L1414
import Conway.Z11Kernel.L1415

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1405 : rowOpen [345264, 3688684] 4 296 8 22 [10, 8] = true := by
  decide +kernel

theorem step_1405_0 : step 0 [345264, 3688684] 4 296 8 22 5 [10, 8] = some (5, 296, 8, 22, 5, [10, 8]) := by
  decide +kernel

theorem step_1405_1 : step 1 [345264, 3688684] 4 296 8 22 5 [10, 8] = some (5, 1592, 7, 21, 5, [8, 6]) := by
  decide +kernel

theorem step_1405_2 : step 2 [345264, 3688684] 4 296 8 22 5 [10, 8] = some (5, 2888, 6, 18, 5, [6, 4]) := by
  decide +kernel

theorem step_1405_3 : step 3 [345264, 3688684] 4 296 8 22 5 [10, 8] = some (5, 4184, 5, 13, 5, [4, 2]) := by
  decide +kernel

theorem step_1405_4 : step 4 [345264, 3688684] 4 296 8 22 5 [10, 8] = some (5, 5480, 4, 6, 5, [2, 0]) := by
  decide +kernel

theorem step_1405_5 : step 5 [345264, 3688684] 4 296 8 22 5 [10, 8] = none := by
  decide +kernel

theorem shape_1405 : search 179 [345264, 3688684] 4 296 8 22 5 9 [10, 8] =
    (((((search 178 [345264, 3688684] 5 296 8 22 5 9 [10, 8] ++ search 178 [345264, 3688684] 5 1592 7 21 5 9 [8, 6]) ++ search 178 [345264, 3688684] 5 2888 6 18 5 9 [6, 4]) ++ search 178 [345264, 3688684] 5 4184 5 13 5 9 [4, 2]) ++ search 178 [345264, 3688684] 5 5480 4 6 5 9 [2, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1405]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1405_0, step_1405_1, step_1405_2, step_1405_3, step_1405_4, step_1405_5]

theorem empty_1405 : search 179 [345264, 3688684] 4 296 8 22 5 9 [10, 8] = [] := by
  rw [shape_1405]
  rw [leaf_1406, empty_1407, leaf_1413, leaf_1414, leaf_1415]
  rfl
