import Conway.Z11Kernel
import Conway.Z11Kernel.E1452
import Conway.Z11Kernel.L1476

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1451 : rowOpen [345264] 5 1780 4 6 [2] = true := by
  decide +kernel

theorem step_1451_0 : step 0 [345264] 5 1780 4 6 5 [2] = some (6, 1780, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1451_1 : step 1 [345264] 5 1780 4 6 5 [2] = some (6, 9556, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_1451_2 : step 2 [345264] 5 1780 4 6 5 [2] = none := by
  decide +kernel

theorem step_1451_3 : step 3 [345264] 5 1780 4 6 5 [2] = none := by
  decide +kernel

theorem step_1451_4 : step 4 [345264] 5 1780 4 6 5 [2] = none := by
  decide +kernel

theorem step_1451_5 : step 5 [345264] 5 1780 4 6 5 [2] = none := by
  decide +kernel

theorem shape_1451 : search 186 [345264] 5 1780 4 6 5 9 [2] =
    (((((search 185 [345264] 6 1780 4 6 5 9 [2] ++ search 185 [345264] 6 9556 3 5 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1451]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1451_0, step_1451_1, step_1451_2, step_1451_3, step_1451_4, step_1451_5]

theorem empty_1451 : search 186 [345264] 5 1780 4 6 5 9 [2] = [] := by
  rw [shape_1451]
  rw [empty_1452, leaf_1476]
  rfl
