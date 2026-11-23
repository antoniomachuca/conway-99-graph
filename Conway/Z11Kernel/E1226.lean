import Conway.Z11Kernel
import Conway.Z11Kernel.E1227
import Conway.Z11Kernel.E1291
import Conway.Z11Kernel.E1375
import Conway.Z11Kernel.L1422

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1226 : rowOpen [345264] 4 268 6 10 [6] = true := by
  decide +kernel

theorem step_1226_0 : step 0 [345264] 4 268 6 10 5 [6] = some (5, 268, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_1226_1 : step 1 [345264] 4 268 6 10 5 [6] = some (5, 1564, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_1226_2 : step 2 [345264] 4 268 6 10 5 [6] = some (5, 2860, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1226_3 : step 3 [345264] 4 268 6 10 5 [6] = some (5, 4156, 3, 1, 5, [0]) := by
  decide +kernel

theorem step_1226_4 : step 4 [345264] 4 268 6 10 5 [6] = none := by
  decide +kernel

theorem step_1226_5 : step 5 [345264] 4 268 6 10 5 [6] = none := by
  decide +kernel

theorem shape_1226 : search 187 [345264] 4 268 6 10 5 9 [6] =
    (((((search 186 [345264] 5 268 6 10 5 9 [6] ++ search 186 [345264] 5 1564 5 9 5 9 [4]) ++ search 186 [345264] 5 2860 4 6 5 9 [2]) ++ search 186 [345264] 5 4156 3 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1226]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1226_0, step_1226_1, step_1226_2, step_1226_3, step_1226_4, step_1226_5]

theorem empty_1226 : search 187 [345264] 4 268 6 10 5 9 [6] = [] := by
  rw [shape_1226]
  rw [empty_1227, empty_1291, empty_1375, leaf_1422]
  rfl
