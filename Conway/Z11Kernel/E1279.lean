import Conway.Z11Kernel
import Conway.Z11Kernel.L1280
import Conway.Z11Kernel.L1281
import Conway.Z11Kernel.L1282
import Conway.Z11Kernel.L1283
import Conway.Z11Kernel.L1284

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1279 : rowOpen [345264, 3701644] 4 296 8 22 [10, 8] = true := by
  decide +kernel

theorem step_1279_0 : step 0 [345264, 3701644] 4 296 8 22 5 [10, 8] = some (5, 296, 8, 22, 5, [10, 8]) := by
  decide +kernel

theorem step_1279_1 : step 1 [345264, 3701644] 4 296 8 22 5 [10, 8] = some (5, 1592, 7, 21, 5, [8, 8]) := by
  decide +kernel

theorem step_1279_2 : step 2 [345264, 3701644] 4 296 8 22 5 [10, 8] = some (5, 2888, 6, 18, 5, [6, 8]) := by
  decide +kernel

theorem step_1279_3 : step 3 [345264, 3701644] 4 296 8 22 5 [10, 8] = some (5, 4184, 5, 13, 5, [4, 8]) := by
  decide +kernel

theorem step_1279_4 : step 4 [345264, 3701644] 4 296 8 22 5 [10, 8] = some (5, 5480, 4, 6, 5, [2, 8]) := by
  decide +kernel

theorem step_1279_5 : step 5 [345264, 3701644] 4 296 8 22 5 [10, 8] = none := by
  decide +kernel

theorem shape_1279 : search 179 [345264, 3701644] 4 296 8 22 5 9 [10, 8] =
    (((((search 178 [345264, 3701644] 5 296 8 22 5 9 [10, 8] ++ search 178 [345264, 3701644] 5 1592 7 21 5 9 [8, 8]) ++ search 178 [345264, 3701644] 5 2888 6 18 5 9 [6, 8]) ++ search 178 [345264, 3701644] 5 4184 5 13 5 9 [4, 8]) ++ search 178 [345264, 3701644] 5 5480 4 6 5 9 [2, 8]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1279]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1279_0, step_1279_1, step_1279_2, step_1279_3, step_1279_4, step_1279_5]

theorem empty_1279 : search 179 [345264, 3701644] 4 296 8 22 5 9 [10, 8] = [] := by
  rw [shape_1279]
  rw [leaf_1280, leaf_1281, leaf_1282, leaf_1283, leaf_1284]
  rfl
