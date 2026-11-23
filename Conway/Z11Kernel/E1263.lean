import Conway.Z11Kernel
import Conway.Z11Kernel.E1264
import Conway.Z11Kernel.E1277
import Conway.Z11Kernel.L1288

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1263 : rowOpen [345264, 3701644] 2 8 11 29 [16, 11] = true := by
  decide +kernel

theorem step_1263_0 : step 0 [345264, 3701644] 2 8 11 29 5 [16, 11] = some (3, 8, 11, 29, 5, [16, 11]) := by
  decide +kernel

theorem step_1263_1 : step 1 [345264, 3701644] 2 8 11 29 5 [16, 11] = none := by
  decide +kernel

theorem step_1263_2 : step 2 [345264, 3701644] 2 8 11 29 5 [16, 11] = some (3, 80, 9, 23, 5, [12, 9]) := by
  decide +kernel

theorem step_1263_3 : step 3 [345264, 3701644] 2 8 11 29 5 [16, 11] = none := by
  decide +kernel

theorem step_1263_4 : step 4 [345264, 3701644] 2 8 11 29 5 [16, 11] = some (3, 152, 7, 9, 5, [8, 7]) := by
  decide +kernel

theorem step_1263_5 : step 5 [345264, 3701644] 2 8 11 29 5 [16, 11] = none := by
  decide +kernel

theorem shape_1263 : search 181 [345264, 3701644] 2 8 11 29 5 9 [16, 11] =
    (((((search 180 [345264, 3701644] 3 8 11 29 5 9 [16, 11] ++ []) ++ search 180 [345264, 3701644] 3 80 9 23 5 9 [12, 9]) ++ []) ++ search 180 [345264, 3701644] 3 152 7 9 5 9 [8, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1263]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1263_0, step_1263_1, step_1263_2, step_1263_3, step_1263_4, step_1263_5]

theorem empty_1263 : search 181 [345264, 3701644] 2 8 11 29 5 9 [16, 11] = [] := by
  rw [shape_1263]
  rw [empty_1264, empty_1277, leaf_1288]
  rfl
