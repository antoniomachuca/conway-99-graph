import Conway.Z11Kernel
import Conway.Z11Kernel.L1425
import Conway.Z11Kernel.E1426
import Conway.Z11Kernel.L1450

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1424 : rowOpen [345264] 5 484 5 7 [4] = true := by
  decide +kernel

theorem step_1424_0 : step 0 [345264] 5 484 5 7 5 [4] = some (6, 484, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_1424_1 : step 1 [345264] 5 484 5 7 5 [4] = some (6, 8260, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1424_2 : step 2 [345264] 5 484 5 7 5 [4] = some (6, 16036, 3, 3, 5, [0]) := by
  decide +kernel

theorem step_1424_3 : step 3 [345264] 5 484 5 7 5 [4] = none := by
  decide +kernel

theorem step_1424_4 : step 4 [345264] 5 484 5 7 5 [4] = none := by
  decide +kernel

theorem step_1424_5 : step 5 [345264] 5 484 5 7 5 [4] = none := by
  decide +kernel

theorem shape_1424 : search 186 [345264] 5 484 5 7 5 9 [4] =
    (((((search 185 [345264] 6 484 5 7 5 9 [4] ++ search 185 [345264] 6 8260 4 6 5 9 [2]) ++ search 185 [345264] 6 16036 3 3 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1424]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1424_0, step_1424_1, step_1424_2, step_1424_3, step_1424_4, step_1424_5]

theorem empty_1424 : search 186 [345264] 5 484 5 7 5 9 [4] = [] := by
  rw [shape_1424]
  rw [leaf_1425, empty_1426, leaf_1450]
  rfl
