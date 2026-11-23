import Conway.Z11Kernel
import Conway.Z11Kernel.L1067
import Conway.Z11Kernel.E1068
import Conway.Z11Kernel.E1087
import Conway.Z11Kernel.L1105

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1066 : rowOpen [345264] 5 1528 6 10 [6] = true := by
  decide +kernel

theorem step_1066_0 : step 0 [345264] 5 1528 6 10 5 [6] = some (6, 1528, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_1066_1 : step 1 [345264] 5 1528 6 10 5 [6] = some (6, 9304, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_1066_2 : step 2 [345264] 5 1528 6 10 5 [6] = some (6, 17080, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1066_3 : step 3 [345264] 5 1528 6 10 5 [6] = some (6, 24856, 3, 1, 5, [0]) := by
  decide +kernel

theorem step_1066_4 : step 4 [345264] 5 1528 6 10 5 [6] = none := by
  decide +kernel

theorem step_1066_5 : step 5 [345264] 5 1528 6 10 5 [6] = none := by
  decide +kernel

theorem shape_1066 : search 186 [345264] 5 1528 6 10 5 9 [6] =
    (((((search 185 [345264] 6 1528 6 10 5 9 [6] ++ search 185 [345264] 6 9304 5 9 5 9 [4]) ++ search 185 [345264] 6 17080 4 6 5 9 [2]) ++ search 185 [345264] 6 24856 3 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1066]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1066_0, step_1066_1, step_1066_2, step_1066_3, step_1066_4, step_1066_5]

theorem empty_1066 : search 186 [345264] 5 1528 6 10 5 9 [6] = [] := by
  rw [shape_1066]
  rw [leaf_1067, empty_1068, empty_1087, leaf_1105]
  rfl
