import Conway.Z11Kernel
import Conway.Z11Kernel.L1183
import Conway.Z11Kernel.L1184
import Conway.Z11Kernel.L1185
import Conway.Z11Kernel.L1186
import Conway.Z11Kernel.L1187
import Conway.Z11Kernel.L1188

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1182 : rowOpen [345264, 3702724] 3 8 11 29 [16, 11] = true := by
  decide +kernel

theorem step_1182_0 : step 0 [345264, 3702724] 3 8 11 29 5 [16, 11] = some (4, 8, 11, 29, 5, [16, 11]) := by
  decide +kernel

theorem step_1182_1 : step 1 [345264, 3702724] 3 8 11 29 5 [16, 11] = some (4, 224, 10, 28, 5, [14, 11]) := by
  decide +kernel

theorem step_1182_2 : step 2 [345264, 3702724] 3 8 11 29 5 [16, 11] = some (4, 440, 9, 25, 5, [12, 11]) := by
  decide +kernel

theorem step_1182_3 : step 3 [345264, 3702724] 3 8 11 29 5 [16, 11] = some (4, 656, 8, 20, 5, [10, 11]) := by
  decide +kernel

theorem step_1182_4 : step 4 [345264, 3702724] 3 8 11 29 5 [16, 11] = some (4, 872, 7, 13, 5, [8, 11]) := by
  decide +kernel

theorem step_1182_5 : step 5 [345264, 3702724] 3 8 11 29 5 [16, 11] = some (4, 1088, 6, 4, 5, [6, 11]) := by
  decide +kernel

theorem shape_1182 : search 180 [345264, 3702724] 3 8 11 29 5 9 [16, 11] =
    (((((search 179 [345264, 3702724] 4 8 11 29 5 9 [16, 11] ++ search 179 [345264, 3702724] 4 224 10 28 5 9 [14, 11]) ++ search 179 [345264, 3702724] 4 440 9 25 5 9 [12, 11]) ++ search 179 [345264, 3702724] 4 656 8 20 5 9 [10, 11]) ++ search 179 [345264, 3702724] 4 872 7 13 5 9 [8, 11]) ++ search 179 [345264, 3702724] 4 1088 6 4 5 9 [6, 11]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1182]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1182_0, step_1182_1, step_1182_2, step_1182_3, step_1182_4, step_1182_5]

theorem empty_1182 : search 180 [345264, 3702724] 3 8 11 29 5 9 [16, 11] = [] := by
  rw [shape_1182]
  rw [leaf_1183, leaf_1184, leaf_1185, leaf_1186, leaf_1187, leaf_1188]
  rfl
