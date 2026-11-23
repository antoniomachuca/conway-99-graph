import Conway.Z11Kernel
import Conway.Z11Kernel.L1129
import Conway.Z11Kernel.E1130
import Conway.Z11Kernel.L1146

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1128 : rowOpen [345264] 4 448 6 8 [6] = true := by
  decide +kernel

theorem step_1128_0 : step 0 [345264] 4 448 6 8 5 [6] = some (5, 448, 6, 8, 5, [6]) := by
  decide +kernel

theorem step_1128_1 : step 1 [345264] 4 448 6 8 5 [6] = some (5, 1744, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_1128_2 : step 2 [345264] 4 448 6 8 5 [6] = some (5, 3040, 4, 4, 5, [2]) := by
  decide +kernel

theorem step_1128_3 : step 3 [345264] 4 448 6 8 5 [6] = none := by
  decide +kernel

theorem step_1128_4 : step 4 [345264] 4 448 6 8 5 [6] = none := by
  decide +kernel

theorem step_1128_5 : step 5 [345264] 4 448 6 8 5 [6] = none := by
  decide +kernel

theorem shape_1128 : search 187 [345264] 4 448 6 8 5 9 [6] =
    (((((search 186 [345264] 5 448 6 8 5 9 [6] ++ search 186 [345264] 5 1744 5 7 5 9 [4]) ++ search 186 [345264] 5 3040 4 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1128]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1128_0, step_1128_1, step_1128_2, step_1128_3, step_1128_4, step_1128_5]

theorem empty_1128 : search 187 [345264] 4 448 6 8 5 9 [6] = [] := by
  rw [shape_1128]
  rw [leaf_1129, empty_1130, leaf_1146]
  rfl
