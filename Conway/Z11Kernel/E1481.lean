import Conway.Z11Kernel
import Conway.Z11Kernel.L1482
import Conway.Z11Kernel.L1483
import Conway.Z11Kernel.L1484

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1481 : rowOpen [345264] 4 304 5 7 [4] = true := by
  decide +kernel

theorem step_1481_0 : step 0 [345264] 4 304 5 7 5 [4] = some (5, 304, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_1481_1 : step 1 [345264] 4 304 5 7 5 [4] = some (5, 1600, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1481_2 : step 2 [345264] 4 304 5 7 5 [4] = some (5, 2896, 3, 3, 5, [0]) := by
  decide +kernel

theorem step_1481_3 : step 3 [345264] 4 304 5 7 5 [4] = none := by
  decide +kernel

theorem step_1481_4 : step 4 [345264] 4 304 5 7 5 [4] = none := by
  decide +kernel

theorem step_1481_5 : step 5 [345264] 4 304 5 7 5 [4] = none := by
  decide +kernel

theorem shape_1481 : search 187 [345264] 4 304 5 7 5 9 [4] =
    (((((search 186 [345264] 5 304 5 7 5 9 [4] ++ search 186 [345264] 5 1600 4 6 5 9 [2]) ++ search 186 [345264] 5 2896 3 3 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1481]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1481_0, step_1481_1, step_1481_2, step_1481_3, step_1481_4, step_1481_5]

theorem empty_1481 : search 187 [345264] 4 304 5 7 5 9 [4] = [] := by
  rw [shape_1481]
  rw [leaf_1482, leaf_1483, leaf_1484]
  rfl
