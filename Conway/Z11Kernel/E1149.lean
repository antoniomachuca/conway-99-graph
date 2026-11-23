import Conway.Z11Kernel
import Conway.Z11Kernel.L1150
import Conway.Z11Kernel.E1151
import Conway.Z11Kernel.E1198
import Conway.Z11Kernel.L1225

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1149 : rowOpen [345264] 4 52 7 11 [8] = true := by
  decide +kernel

theorem step_1149_0 : step 0 [345264] 4 52 7 11 5 [8] = some (5, 52, 7, 11, 5, [8]) := by
  decide +kernel

theorem step_1149_1 : step 1 [345264] 4 52 7 11 5 [8] = some (5, 1348, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_1149_2 : step 2 [345264] 4 52 7 11 5 [8] = some (5, 2644, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_1149_3 : step 3 [345264] 4 52 7 11 5 [8] = some (5, 3940, 4, 2, 5, [2]) := by
  decide +kernel

theorem step_1149_4 : step 4 [345264] 4 52 7 11 5 [8] = none := by
  decide +kernel

theorem step_1149_5 : step 5 [345264] 4 52 7 11 5 [8] = none := by
  decide +kernel

theorem shape_1149 : search 187 [345264] 4 52 7 11 5 9 [8] =
    (((((search 186 [345264] 5 52 7 11 5 9 [8] ++ search 186 [345264] 5 1348 6 10 5 9 [6]) ++ search 186 [345264] 5 2644 5 7 5 9 [4]) ++ search 186 [345264] 5 3940 4 2 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1149]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1149_0, step_1149_1, step_1149_2, step_1149_3, step_1149_4, step_1149_5]

theorem empty_1149 : search 187 [345264] 4 52 7 11 5 9 [8] = [] := by
  rw [shape_1149]
  rw [leaf_1150, empty_1151, empty_1198, leaf_1225]
  rfl
