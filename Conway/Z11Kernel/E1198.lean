import Conway.Z11Kernel
import Conway.Z11Kernel.L1199
import Conway.Z11Kernel.E1200
import Conway.Z11Kernel.L1224

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1198 : rowOpen [345264] 5 2644 5 7 [4] = true := by
  decide +kernel

theorem step_1198_0 : step 0 [345264] 5 2644 5 7 5 [4] = some (6, 2644, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_1198_1 : step 1 [345264] 5 2644 5 7 5 [4] = some (6, 10420, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1198_2 : step 2 [345264] 5 2644 5 7 5 [4] = some (6, 18196, 3, 3, 5, [0]) := by
  decide +kernel

theorem step_1198_3 : step 3 [345264] 5 2644 5 7 5 [4] = none := by
  decide +kernel

theorem step_1198_4 : step 4 [345264] 5 2644 5 7 5 [4] = none := by
  decide +kernel

theorem step_1198_5 : step 5 [345264] 5 2644 5 7 5 [4] = none := by
  decide +kernel

theorem shape_1198 : search 186 [345264] 5 2644 5 7 5 9 [4] =
    (((((search 185 [345264] 6 2644 5 7 5 9 [4] ++ search 185 [345264] 6 10420 4 6 5 9 [2]) ++ search 185 [345264] 6 18196 3 3 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1198]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1198_0, step_1198_1, step_1198_2, step_1198_3, step_1198_4, step_1198_5]

theorem empty_1198 : search 186 [345264] 5 2644 5 7 5 9 [4] = [] := by
  rw [shape_1198]
  rw [leaf_1199, empty_1200, leaf_1224]
  rfl
