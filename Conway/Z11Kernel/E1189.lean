import Conway.Z11Kernel
import Conway.Z11Kernel.L1190
import Conway.Z11Kernel.L1191
import Conway.Z11Kernel.L1192
import Conway.Z11Kernel.L1193
import Conway.Z11Kernel.L1194

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1189 : rowOpen [345264, 3702724] 3 80 9 23 [12, 9] = true := by
  decide +kernel

theorem step_1189_0 : step 0 [345264, 3702724] 3 80 9 23 5 [12, 9] = some (4, 80, 9, 23, 5, [12, 9]) := by
  decide +kernel

theorem step_1189_1 : step 1 [345264, 3702724] 3 80 9 23 5 [12, 9] = some (4, 296, 8, 22, 5, [10, 9]) := by
  decide +kernel

theorem step_1189_2 : step 2 [345264, 3702724] 3 80 9 23 5 [12, 9] = some (4, 512, 7, 19, 5, [8, 9]) := by
  decide +kernel

theorem step_1189_3 : step 3 [345264, 3702724] 3 80 9 23 5 [12, 9] = some (4, 728, 6, 14, 5, [6, 9]) := by
  decide +kernel

theorem step_1189_4 : step 4 [345264, 3702724] 3 80 9 23 5 [12, 9] = some (4, 944, 5, 7, 5, [4, 9]) := by
  decide +kernel

theorem step_1189_5 : step 5 [345264, 3702724] 3 80 9 23 5 [12, 9] = none := by
  decide +kernel

theorem shape_1189 : search 180 [345264, 3702724] 3 80 9 23 5 9 [12, 9] =
    (((((search 179 [345264, 3702724] 4 80 9 23 5 9 [12, 9] ++ search 179 [345264, 3702724] 4 296 8 22 5 9 [10, 9]) ++ search 179 [345264, 3702724] 4 512 7 19 5 9 [8, 9]) ++ search 179 [345264, 3702724] 4 728 6 14 5 9 [6, 9]) ++ search 179 [345264, 3702724] 4 944 5 7 5 9 [4, 9]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1189]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1189_0, step_1189_1, step_1189_2, step_1189_3, step_1189_4, step_1189_5]

theorem empty_1189 : search 180 [345264, 3702724] 3 80 9 23 5 9 [12, 9] = [] := by
  rw [shape_1189]
  rw [leaf_1190, leaf_1191, leaf_1192, leaf_1193, leaf_1194]
  rfl
