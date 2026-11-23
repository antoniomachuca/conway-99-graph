import Conway.Z11Kernel
import Conway.Z11Kernel.L1469
import Conway.Z11Kernel.L1470
import Conway.Z11Kernel.L1471
import Conway.Z11Kernel.L1472
import Conway.Z11Kernel.L1473

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1468 : rowOpen [345264, 3687604] 3 80 9 23 [12, 9] = true := by
  decide +kernel

theorem step_1468_0 : step 0 [345264, 3687604] 3 80 9 23 5 [12, 9] = some (4, 80, 9, 23, 5, [12, 9]) := by
  decide +kernel

theorem step_1468_1 : step 1 [345264, 3687604] 3 80 9 23 5 [12, 9] = some (4, 296, 8, 22, 5, [10, 7]) := by
  decide +kernel

theorem step_1468_2 : step 2 [345264, 3687604] 3 80 9 23 5 [12, 9] = some (4, 512, 7, 19, 5, [8, 5]) := by
  decide +kernel

theorem step_1468_3 : step 3 [345264, 3687604] 3 80 9 23 5 [12, 9] = some (4, 728, 6, 14, 5, [6, 3]) := by
  decide +kernel

theorem step_1468_4 : step 4 [345264, 3687604] 3 80 9 23 5 [12, 9] = some (4, 944, 5, 7, 5, [4, 1]) := by
  decide +kernel

theorem step_1468_5 : step 5 [345264, 3687604] 3 80 9 23 5 [12, 9] = none := by
  decide +kernel

theorem shape_1468 : search 180 [345264, 3687604] 3 80 9 23 5 9 [12, 9] =
    (((((search 179 [345264, 3687604] 4 80 9 23 5 9 [12, 9] ++ search 179 [345264, 3687604] 4 296 8 22 5 9 [10, 7]) ++ search 179 [345264, 3687604] 4 512 7 19 5 9 [8, 5]) ++ search 179 [345264, 3687604] 4 728 6 14 5 9 [6, 3]) ++ search 179 [345264, 3687604] 4 944 5 7 5 9 [4, 1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1468]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1468_0, step_1468_1, step_1468_2, step_1468_3, step_1468_4, step_1468_5]

theorem empty_1468 : search 180 [345264, 3687604] 3 80 9 23 5 9 [12, 9] = [] := by
  rw [shape_1468]
  rw [leaf_1469, leaf_1470, leaf_1471, leaf_1472, leaf_1473]
  rfl
