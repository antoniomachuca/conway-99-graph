import Conway.Z11Kernel
import Conway.Z11Kernel.L1368
import Conway.Z11Kernel.L1369
import Conway.Z11Kernel.L1370
import Conway.Z11Kernel.L1371
import Conway.Z11Kernel.L1372

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1367 : rowOpen [345264, 3461884] 3 80 9 23 [12, 9] = true := by
  decide +kernel

theorem step_1367_0 : step 0 [345264, 3461884] 3 80 9 23 5 [12, 9] = some (4, 80, 9, 23, 5, [12, 9]) := by
  decide +kernel

theorem step_1367_1 : step 1 [345264, 3461884] 3 80 9 23 5 [12, 9] = some (4, 296, 8, 22, 5, [10, 8]) := by
  decide +kernel

theorem step_1367_2 : step 2 [345264, 3461884] 3 80 9 23 5 [12, 9] = some (4, 512, 7, 19, 5, [8, 7]) := by
  decide +kernel

theorem step_1367_3 : step 3 [345264, 3461884] 3 80 9 23 5 [12, 9] = some (4, 728, 6, 14, 5, [6, 6]) := by
  decide +kernel

theorem step_1367_4 : step 4 [345264, 3461884] 3 80 9 23 5 [12, 9] = some (4, 944, 5, 7, 5, [4, 5]) := by
  decide +kernel

theorem step_1367_5 : step 5 [345264, 3461884] 3 80 9 23 5 [12, 9] = none := by
  decide +kernel

theorem shape_1367 : search 180 [345264, 3461884] 3 80 9 23 5 9 [12, 9] =
    (((((search 179 [345264, 3461884] 4 80 9 23 5 9 [12, 9] ++ search 179 [345264, 3461884] 4 296 8 22 5 9 [10, 8]) ++ search 179 [345264, 3461884] 4 512 7 19 5 9 [8, 7]) ++ search 179 [345264, 3461884] 4 728 6 14 5 9 [6, 6]) ++ search 179 [345264, 3461884] 4 944 5 7 5 9 [4, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1367]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1367_0, step_1367_1, step_1367_2, step_1367_3, step_1367_4, step_1367_5]

theorem empty_1367 : search 180 [345264, 3461884] 3 80 9 23 5 9 [12, 9] = [] := by
  rw [shape_1367]
  rw [leaf_1368, leaf_1369, leaf_1370, leaf_1371, leaf_1372]
  rfl
