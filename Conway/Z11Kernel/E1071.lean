import Conway.Z11Kernel
import Conway.Z11Kernel.L1072
import Conway.Z11Kernel.L1073
import Conway.Z11Kernel.E1074

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1071 : rowOpen [345264] 7 102616 3 5 [2] = true := by
  decide +kernel

theorem step_1071_0 : step 0 [345264] 7 102616 3 5 5 [2] = some (8, 102616, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_1071_1 : step 1 [345264] 7 102616 3 5 5 [2] = some (8, 382552, 2, 4, 5, [1]) := by
  decide +kernel

theorem step_1071_2 : step 2 [345264] 7 102616 3 5 5 [2] = some (8, 662488, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1071_3 : step 3 [345264] 7 102616 3 5 5 [2] = none := by
  decide +kernel

theorem step_1071_4 : step 4 [345264] 7 102616 3 5 5 [2] = none := by
  decide +kernel

theorem step_1071_5 : step 5 [345264] 7 102616 3 5 5 [2] = none := by
  decide +kernel

theorem shape_1071 : search 184 [345264] 7 102616 3 5 5 9 [2] =
    (((((search 183 [345264] 8 102616 3 5 5 9 [2] ++ search 183 [345264] 8 382552 2 4 5 9 [1]) ++ search 183 [345264] 8 662488 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1071]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1071_0, step_1071_1, step_1071_2, step_1071_3, step_1071_4, step_1071_5]

theorem empty_1071 : search 184 [345264] 7 102616 3 5 5 9 [2] = [] := by
  rw [shape_1071]
  rw [leaf_1072, leaf_1073, empty_1074]
  rfl
