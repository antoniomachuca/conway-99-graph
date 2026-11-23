import Conway.Z11Kernel
import Conway.Z11Kernel.L1278
import Conway.Z11Kernel.E1279
import Conway.Z11Kernel.L1285
import Conway.Z11Kernel.L1286
import Conway.Z11Kernel.L1287

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1277 : rowOpen [345264, 3701644] 3 80 9 23 [12, 9] = true := by
  decide +kernel

theorem step_1277_0 : step 0 [345264, 3701644] 3 80 9 23 5 [12, 9] = some (4, 80, 9, 23, 5, [12, 9]) := by
  decide +kernel

theorem step_1277_1 : step 1 [345264, 3701644] 3 80 9 23 5 [12, 9] = some (4, 296, 8, 22, 5, [10, 8]) := by
  decide +kernel

theorem step_1277_2 : step 2 [345264, 3701644] 3 80 9 23 5 [12, 9] = some (4, 512, 7, 19, 5, [8, 7]) := by
  decide +kernel

theorem step_1277_3 : step 3 [345264, 3701644] 3 80 9 23 5 [12, 9] = some (4, 728, 6, 14, 5, [6, 6]) := by
  decide +kernel

theorem step_1277_4 : step 4 [345264, 3701644] 3 80 9 23 5 [12, 9] = some (4, 944, 5, 7, 5, [4, 5]) := by
  decide +kernel

theorem step_1277_5 : step 5 [345264, 3701644] 3 80 9 23 5 [12, 9] = none := by
  decide +kernel

theorem shape_1277 : search 180 [345264, 3701644] 3 80 9 23 5 9 [12, 9] =
    (((((search 179 [345264, 3701644] 4 80 9 23 5 9 [12, 9] ++ search 179 [345264, 3701644] 4 296 8 22 5 9 [10, 8]) ++ search 179 [345264, 3701644] 4 512 7 19 5 9 [8, 7]) ++ search 179 [345264, 3701644] 4 728 6 14 5 9 [6, 6]) ++ search 179 [345264, 3701644] 4 944 5 7 5 9 [4, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1277]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1277_0, step_1277_1, step_1277_2, step_1277_3, step_1277_4, step_1277_5]

theorem empty_1277 : search 180 [345264, 3701644] 3 80 9 23 5 9 [12, 9] = [] := by
  rw [shape_1277]
  rw [leaf_1278, empty_1279, leaf_1285, leaf_1286, leaf_1287]
  rfl
