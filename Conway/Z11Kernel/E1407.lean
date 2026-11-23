import Conway.Z11Kernel
import Conway.Z11Kernel.L1408
import Conway.Z11Kernel.L1409
import Conway.Z11Kernel.L1410
import Conway.Z11Kernel.L1411
import Conway.Z11Kernel.L1412

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1407 : rowOpen [345264, 3688684] 5 1592 7 21 [8, 6] = true := by
  decide +kernel

theorem step_1407_0 : step 0 [345264, 3688684] 5 1592 7 21 5 [8, 6] = some (6, 1592, 7, 21, 5, [8, 6]) := by
  decide +kernel

theorem step_1407_1 : step 1 [345264, 3688684] 5 1592 7 21 5 [8, 6] = some (6, 9368, 6, 20, 5, [6, 6]) := by
  decide +kernel

theorem step_1407_2 : step 2 [345264, 3688684] 5 1592 7 21 5 [8, 6] = some (6, 17144, 5, 17, 5, [4, 6]) := by
  decide +kernel

theorem step_1407_3 : step 3 [345264, 3688684] 5 1592 7 21 5 [8, 6] = some (6, 24920, 4, 12, 5, [2, 6]) := by
  decide +kernel

theorem step_1407_4 : step 4 [345264, 3688684] 5 1592 7 21 5 [8, 6] = some (6, 32696, 3, 5, 5, [0, 6]) := by
  decide +kernel

theorem step_1407_5 : step 5 [345264, 3688684] 5 1592 7 21 5 [8, 6] = none := by
  decide +kernel

theorem shape_1407 : search 178 [345264, 3688684] 5 1592 7 21 5 9 [8, 6] =
    (((((search 177 [345264, 3688684] 6 1592 7 21 5 9 [8, 6] ++ search 177 [345264, 3688684] 6 9368 6 20 5 9 [6, 6]) ++ search 177 [345264, 3688684] 6 17144 5 17 5 9 [4, 6]) ++ search 177 [345264, 3688684] 6 24920 4 12 5 9 [2, 6]) ++ search 177 [345264, 3688684] 6 32696 3 5 5 9 [0, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1407]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1407_0, step_1407_1, step_1407_2, step_1407_3, step_1407_4, step_1407_5]

theorem empty_1407 : search 178 [345264, 3688684] 5 1592 7 21 5 9 [8, 6] = [] := by
  rw [shape_1407]
  rw [leaf_1408, leaf_1409, leaf_1410, leaf_1411, leaf_1412]
  rfl
