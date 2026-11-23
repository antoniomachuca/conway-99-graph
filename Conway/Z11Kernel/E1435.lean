import Conway.Z11Kernel
import Conway.Z11Kernel.L1436
import Conway.Z11Kernel.L1437
import Conway.Z11Kernel.L1438
import Conway.Z11Kernel.L1439
import Conway.Z11Kernel.L1440
import Conway.Z11Kernel.L1441

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1435 : rowOpen [345264, 3694084] 3 8 11 29 [16, 11] = true := by
  decide +kernel

theorem step_1435_0 : step 0 [345264, 3694084] 3 8 11 29 5 [16, 11] = some (4, 8, 11, 29, 5, [16, 11]) := by
  decide +kernel

theorem step_1435_1 : step 1 [345264, 3694084] 3 8 11 29 5 [16, 11] = some (4, 224, 10, 28, 5, [14, 9]) := by
  decide +kernel

theorem step_1435_2 : step 2 [345264, 3694084] 3 8 11 29 5 [16, 11] = some (4, 440, 9, 25, 5, [12, 7]) := by
  decide +kernel

theorem step_1435_3 : step 3 [345264, 3694084] 3 8 11 29 5 [16, 11] = some (4, 656, 8, 20, 5, [10, 5]) := by
  decide +kernel

theorem step_1435_4 : step 4 [345264, 3694084] 3 8 11 29 5 [16, 11] = some (4, 872, 7, 13, 5, [8, 3]) := by
  decide +kernel

theorem step_1435_5 : step 5 [345264, 3694084] 3 8 11 29 5 [16, 11] = some (4, 1088, 6, 4, 5, [6, 1]) := by
  decide +kernel

theorem shape_1435 : search 180 [345264, 3694084] 3 8 11 29 5 9 [16, 11] =
    (((((search 179 [345264, 3694084] 4 8 11 29 5 9 [16, 11] ++ search 179 [345264, 3694084] 4 224 10 28 5 9 [14, 9]) ++ search 179 [345264, 3694084] 4 440 9 25 5 9 [12, 7]) ++ search 179 [345264, 3694084] 4 656 8 20 5 9 [10, 5]) ++ search 179 [345264, 3694084] 4 872 7 13 5 9 [8, 3]) ++ search 179 [345264, 3694084] 4 1088 6 4 5 9 [6, 1]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1435]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1435_0, step_1435_1, step_1435_2, step_1435_3, step_1435_4, step_1435_5]

theorem empty_1435 : search 180 [345264, 3694084] 3 8 11 29 5 9 [16, 11] = [] := by
  rw [shape_1435]
  rw [leaf_1436, leaf_1437, leaf_1438, leaf_1439, leaf_1440, leaf_1441]
  rfl
