import Conway.Z11Kernel
import Conway.Z11Kernel.L1265
import Conway.Z11Kernel.E1266
import Conway.Z11Kernel.L1273
import Conway.Z11Kernel.L1274
import Conway.Z11Kernel.L1275
import Conway.Z11Kernel.L1276

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1264 : rowOpen [345264, 3701644] 3 8 11 29 [16, 11] = true := by
  decide +kernel

theorem step_1264_0 : step 0 [345264, 3701644] 3 8 11 29 5 [16, 11] = some (4, 8, 11, 29, 5, [16, 11]) := by
  decide +kernel

theorem step_1264_1 : step 1 [345264, 3701644] 3 8 11 29 5 [16, 11] = some (4, 224, 10, 28, 5, [14, 10]) := by
  decide +kernel

theorem step_1264_2 : step 2 [345264, 3701644] 3 8 11 29 5 [16, 11] = some (4, 440, 9, 25, 5, [12, 9]) := by
  decide +kernel

theorem step_1264_3 : step 3 [345264, 3701644] 3 8 11 29 5 [16, 11] = some (4, 656, 8, 20, 5, [10, 8]) := by
  decide +kernel

theorem step_1264_4 : step 4 [345264, 3701644] 3 8 11 29 5 [16, 11] = some (4, 872, 7, 13, 5, [8, 7]) := by
  decide +kernel

theorem step_1264_5 : step 5 [345264, 3701644] 3 8 11 29 5 [16, 11] = some (4, 1088, 6, 4, 5, [6, 6]) := by
  decide +kernel

theorem shape_1264 : search 180 [345264, 3701644] 3 8 11 29 5 9 [16, 11] =
    (((((search 179 [345264, 3701644] 4 8 11 29 5 9 [16, 11] ++ search 179 [345264, 3701644] 4 224 10 28 5 9 [14, 10]) ++ search 179 [345264, 3701644] 4 440 9 25 5 9 [12, 9]) ++ search 179 [345264, 3701644] 4 656 8 20 5 9 [10, 8]) ++ search 179 [345264, 3701644] 4 872 7 13 5 9 [8, 7]) ++ search 179 [345264, 3701644] 4 1088 6 4 5 9 [6, 6]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1264]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1264_0, step_1264_1, step_1264_2, step_1264_3, step_1264_4, step_1264_5]

theorem empty_1264 : search 180 [345264, 3701644] 3 8 11 29 5 9 [16, 11] = [] := by
  rw [shape_1264]
  rw [leaf_1265, empty_1266, leaf_1273, leaf_1274, leaf_1275, leaf_1276]
  rfl
