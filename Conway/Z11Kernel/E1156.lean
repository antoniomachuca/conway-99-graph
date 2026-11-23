import Conway.Z11Kernel
import Conway.Z11Kernel.L1157
import Conway.Z11Kernel.L1158
import Conway.Z11Kernel.E1159

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1156 : rowOpen [345264] 7 102436 3 5 [2] = true := by
  decide +kernel

theorem step_1156_0 : step 0 [345264] 7 102436 3 5 5 [2] = some (8, 102436, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_1156_1 : step 1 [345264] 7 102436 3 5 5 [2] = some (8, 382372, 2, 4, 5, [1]) := by
  decide +kernel

theorem step_1156_2 : step 2 [345264] 7 102436 3 5 5 [2] = some (8, 662308, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1156_3 : step 3 [345264] 7 102436 3 5 5 [2] = none := by
  decide +kernel

theorem step_1156_4 : step 4 [345264] 7 102436 3 5 5 [2] = none := by
  decide +kernel

theorem step_1156_5 : step 5 [345264] 7 102436 3 5 5 [2] = none := by
  decide +kernel

theorem shape_1156 : search 184 [345264] 7 102436 3 5 5 9 [2] =
    (((((search 183 [345264] 8 102436 3 5 5 9 [2] ++ search 183 [345264] 8 382372 2 4 5 9 [1]) ++ search 183 [345264] 8 662308 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1156]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1156_0, step_1156_1, step_1156_2, step_1156_3, step_1156_4, step_1156_5]

theorem empty_1156 : search 184 [345264] 7 102436 3 5 5 9 [2] = [] := by
  rw [shape_1156]
  rw [leaf_1157, leaf_1158, empty_1159]
  rfl
