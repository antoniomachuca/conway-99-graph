import Conway.Z11Kernel
import Conway.Z11Kernel.L1065
import Conway.Z11Kernel.E1066
import Conway.Z11Kernel.E1106
import Conway.Z11Kernel.L1127

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1064 : rowOpen [345264] 4 232 7 11 [8] = true := by
  decide +kernel

theorem step_1064_0 : step 0 [345264] 4 232 7 11 5 [8] = some (5, 232, 7, 11, 5, [8]) := by
  decide +kernel

theorem step_1064_1 : step 1 [345264] 4 232 7 11 5 [8] = some (5, 1528, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_1064_2 : step 2 [345264] 4 232 7 11 5 [8] = some (5, 2824, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_1064_3 : step 3 [345264] 4 232 7 11 5 [8] = some (5, 4120, 4, 2, 5, [2]) := by
  decide +kernel

theorem step_1064_4 : step 4 [345264] 4 232 7 11 5 [8] = none := by
  decide +kernel

theorem step_1064_5 : step 5 [345264] 4 232 7 11 5 [8] = none := by
  decide +kernel

theorem shape_1064 : search 187 [345264] 4 232 7 11 5 9 [8] =
    (((((search 186 [345264] 5 232 7 11 5 9 [8] ++ search 186 [345264] 5 1528 6 10 5 9 [6]) ++ search 186 [345264] 5 2824 5 7 5 9 [4]) ++ search 186 [345264] 5 4120 4 2 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1064]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1064_0, step_1064_1, step_1064_2, step_1064_3, step_1064_4, step_1064_5]

theorem empty_1064 : search 187 [345264] 4 232 7 11 5 9 [8] = [] := by
  rw [shape_1064]
  rw [leaf_1065, empty_1066, empty_1106, leaf_1127]
  rfl
