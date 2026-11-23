import Conway.Z11Kernel
import Conway.Z11Kernel.L1391
import Conway.Z11Kernel.L1392
import Conway.Z11Kernel.L1393
import Conway.Z11Kernel.L1394
import Conway.Z11Kernel.L1395

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1390 : rowOpen [345264, 3688684] 5 2816 8 24 [10, 6] = true := by
  decide +kernel

theorem step_1390_0 : step 0 [345264, 3688684] 5 2816 8 24 5 [10, 6] = some (6, 2816, 8, 24, 5, [10, 6]) := by
  decide +kernel

theorem step_1390_1 : step 1 [345264, 3688684] 5 2816 8 24 5 [10, 6] = some (6, 10592, 7, 23, 5, [8, 6]) := by
  decide +kernel

theorem step_1390_2 : step 2 [345264, 3688684] 5 2816 8 24 5 [10, 6] = some (6, 18368, 6, 20, 5, [6, 6]) := by
  decide +kernel

theorem step_1390_3 : step 3 [345264, 3688684] 5 2816 8 24 5 [10, 6] = some (6, 26144, 5, 15, 5, [4, 6]) := by
  decide +kernel

theorem step_1390_4 : step 4 [345264, 3688684] 5 2816 8 24 5 [10, 6] = some (6, 33920, 4, 8, 5, [2, 6]) := by
  decide +kernel

theorem step_1390_5 : step 5 [345264, 3688684] 5 2816 8 24 5 [10, 6] = none := by
  decide +kernel

theorem shape_1390 : search 178 [345264, 3688684] 5 2816 8 24 5 9 [10, 6] =
    (((((search 177 [345264, 3688684] 6 2816 8 24 5 9 [10, 6] ++ search 177 [345264, 3688684] 6 10592 7 23 5 9 [8, 6]) ++ search 177 [345264, 3688684] 6 18368 6 20 5 9 [6, 6]) ++ search 177 [345264, 3688684] 6 26144 5 15 5 9 [4, 6]) ++ search 177 [345264, 3688684] 6 33920 4 8 5 9 [2, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1390]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1390_0, step_1390_1, step_1390_2, step_1390_3, step_1390_4, step_1390_5]

theorem empty_1390 : search 178 [345264, 3688684] 5 2816 8 24 5 9 [10, 6] = [] := by
  rw [shape_1390]
  rw [leaf_1391, leaf_1392, leaf_1393, leaf_1394, leaf_1395]
  rfl
