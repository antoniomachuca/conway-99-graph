import Conway.Z11Kernel
import Conway.Z11Kernel.L1133
import Conway.Z11Kernel.E1134
import Conway.Z11Kernel.L1144

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1132 : rowOpen [345264] 6 9520 4 6 [2] = true := by
  decide +kernel

theorem step_1132_0 : step 0 [345264] 6 9520 4 6 5 [2] = some (7, 9520, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1132_1 : step 1 [345264] 6 9520 4 6 5 [2] = some (7, 56176, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_1132_2 : step 2 [345264] 6 9520 4 6 5 [2] = some (7, 102832, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_1132_3 : step 3 [345264] 6 9520 4 6 5 [2] = none := by
  decide +kernel

theorem step_1132_4 : step 4 [345264] 6 9520 4 6 5 [2] = none := by
  decide +kernel

theorem step_1132_5 : step 5 [345264] 6 9520 4 6 5 [2] = none := by
  decide +kernel

theorem shape_1132 : search 185 [345264] 6 9520 4 6 5 9 [2] =
    (((((search 184 [345264] 7 9520 4 6 5 9 [2] ++ search 184 [345264] 7 56176 3 5 5 9 [1]) ++ search 184 [345264] 7 102832 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1132]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1132_0, step_1132_1, step_1132_2, step_1132_3, step_1132_4, step_1132_5]

theorem empty_1132 : search 185 [345264] 6 9520 4 6 5 9 [2] = [] := by
  rw [shape_1132]
  rw [leaf_1133, empty_1134, leaf_1144]
  rfl
