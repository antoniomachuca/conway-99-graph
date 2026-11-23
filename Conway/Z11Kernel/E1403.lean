import Conway.Z11Kernel
import Conway.Z11Kernel.L1404
import Conway.Z11Kernel.E1405
import Conway.Z11Kernel.L1416
import Conway.Z11Kernel.L1417
import Conway.Z11Kernel.L1418

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1403 : rowOpen [345264, 3688684] 3 80 9 23 [12, 9] = true := by
  decide +kernel

theorem step_1403_0 : step 0 [345264, 3688684] 3 80 9 23 5 [12, 9] = some (4, 80, 9, 23, 5, [12, 9]) := by
  decide +kernel

theorem step_1403_1 : step 1 [345264, 3688684] 3 80 9 23 5 [12, 9] = some (4, 296, 8, 22, 5, [10, 8]) := by
  decide +kernel

theorem step_1403_2 : step 2 [345264, 3688684] 3 80 9 23 5 [12, 9] = some (4, 512, 7, 19, 5, [8, 7]) := by
  decide +kernel

theorem step_1403_3 : step 3 [345264, 3688684] 3 80 9 23 5 [12, 9] = some (4, 728, 6, 14, 5, [6, 6]) := by
  decide +kernel

theorem step_1403_4 : step 4 [345264, 3688684] 3 80 9 23 5 [12, 9] = some (4, 944, 5, 7, 5, [4, 5]) := by
  decide +kernel

theorem step_1403_5 : step 5 [345264, 3688684] 3 80 9 23 5 [12, 9] = none := by
  decide +kernel

theorem shape_1403 : search 180 [345264, 3688684] 3 80 9 23 5 9 [12, 9] =
    (((((search 179 [345264, 3688684] 4 80 9 23 5 9 [12, 9] ++ search 179 [345264, 3688684] 4 296 8 22 5 9 [10, 8]) ++ search 179 [345264, 3688684] 4 512 7 19 5 9 [8, 7]) ++ search 179 [345264, 3688684] 4 728 6 14 5 9 [6, 6]) ++ search 179 [345264, 3688684] 4 944 5 7 5 9 [4, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1403]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1403_0, step_1403_1, step_1403_2, step_1403_3, step_1403_4, step_1403_5]

theorem empty_1403 : search 180 [345264, 3688684] 3 80 9 23 5 9 [12, 9] = [] := by
  rw [shape_1403]
  rw [leaf_1404, empty_1405, leaf_1416, leaf_1417, leaf_1418]
  rfl
