import Conway.Z11Kernel
import Conway.Z11Kernel.L1152
import Conway.Z11Kernel.E1153
import Conway.Z11Kernel.E1173
import Conway.Z11Kernel.L1197

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1151 : rowOpen [345264] 5 1348 6 10 [6] = true := by
  decide +kernel

theorem step_1151_0 : step 0 [345264] 5 1348 6 10 5 [6] = some (6, 1348, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_1151_1 : step 1 [345264] 5 1348 6 10 5 [6] = some (6, 9124, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_1151_2 : step 2 [345264] 5 1348 6 10 5 [6] = some (6, 16900, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1151_3 : step 3 [345264] 5 1348 6 10 5 [6] = some (6, 24676, 3, 1, 5, [0]) := by
  decide +kernel

theorem step_1151_4 : step 4 [345264] 5 1348 6 10 5 [6] = none := by
  decide +kernel

theorem step_1151_5 : step 5 [345264] 5 1348 6 10 5 [6] = none := by
  decide +kernel

theorem shape_1151 : search 186 [345264] 5 1348 6 10 5 9 [6] =
    (((((search 185 [345264] 6 1348 6 10 5 9 [6] ++ search 185 [345264] 6 9124 5 9 5 9 [4]) ++ search 185 [345264] 6 16900 4 6 5 9 [2]) ++ search 185 [345264] 6 24676 3 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1151]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1151_0, step_1151_1, step_1151_2, step_1151_3, step_1151_4, step_1151_5]

theorem empty_1151 : search 186 [345264] 5 1348 6 10 5 9 [6] = [] := by
  rw [shape_1151]
  rw [leaf_1152, empty_1153, empty_1173, leaf_1197]
  rfl
