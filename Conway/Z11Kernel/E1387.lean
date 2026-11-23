import Conway.Z11Kernel
import Conway.Z11Kernel.L1388
import Conway.Z11Kernel.L1389
import Conway.Z11Kernel.E1390
import Conway.Z11Kernel.L1396
import Conway.Z11Kernel.L1397
import Conway.Z11Kernel.L1398

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1387 : rowOpen [345264, 3688684] 4 224 10 28 [14, 10] = true := by
  decide +kernel

theorem step_1387_0 : step 0 [345264, 3688684] 4 224 10 28 5 [14, 10] = some (5, 224, 10, 28, 5, [14, 10]) := by
  decide +kernel

theorem step_1387_1 : step 1 [345264, 3688684] 4 224 10 28 5 [14, 10] = some (5, 1520, 9, 27, 5, [12, 8]) := by
  decide +kernel

theorem step_1387_2 : step 2 [345264, 3688684] 4 224 10 28 5 [14, 10] = some (5, 2816, 8, 24, 5, [10, 6]) := by
  decide +kernel

theorem step_1387_3 : step 3 [345264, 3688684] 4 224 10 28 5 [14, 10] = some (5, 4112, 7, 19, 5, [8, 4]) := by
  decide +kernel

theorem step_1387_4 : step 4 [345264, 3688684] 4 224 10 28 5 [14, 10] = some (5, 5408, 6, 12, 5, [6, 2]) := by
  decide +kernel

theorem step_1387_5 : step 5 [345264, 3688684] 4 224 10 28 5 [14, 10] = some (5, 6704, 5, 3, 5, [4, 0]) := by
  decide +kernel

theorem shape_1387 : search 179 [345264, 3688684] 4 224 10 28 5 9 [14, 10] =
    (((((search 178 [345264, 3688684] 5 224 10 28 5 9 [14, 10] ++ search 178 [345264, 3688684] 5 1520 9 27 5 9 [12, 8]) ++ search 178 [345264, 3688684] 5 2816 8 24 5 9 [10, 6]) ++ search 178 [345264, 3688684] 5 4112 7 19 5 9 [8, 4]) ++ search 178 [345264, 3688684] 5 5408 6 12 5 9 [6, 2]) ++ search 178 [345264, 3688684] 5 6704 5 3 5 9 [4, 0]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1387]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1387_0, step_1387_1, step_1387_2, step_1387_3, step_1387_4, step_1387_5]

theorem empty_1387 : search 179 [345264, 3688684] 4 224 10 28 5 9 [14, 10] = [] := by
  rw [shape_1387]
  rw [leaf_1388, leaf_1389, empty_1390, leaf_1396, leaf_1397, leaf_1398]
  rfl
