import Conway.Z11Kernel
import Conway.Z11Kernel.E1292
import Conway.Z11Kernel.E1318
import Conway.Z11Kernel.L1374

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1291 : rowOpen [345264] 5 1564 5 9 [4] = true := by
  decide +kernel

theorem step_1291_0 : step 0 [345264] 5 1564 5 9 5 [4] = some (6, 1564, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_1291_1 : step 1 [345264] 5 1564 5 9 5 [4] = some (6, 9340, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_1291_2 : step 2 [345264] 5 1564 5 9 5 [4] = some (6, 17116, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_1291_3 : step 3 [345264] 5 1564 5 9 5 [4] = none := by
  decide +kernel

theorem step_1291_4 : step 4 [345264] 5 1564 5 9 5 [4] = none := by
  decide +kernel

theorem step_1291_5 : step 5 [345264] 5 1564 5 9 5 [4] = none := by
  decide +kernel

theorem shape_1291 : search 186 [345264] 5 1564 5 9 5 9 [4] =
    (((((search 185 [345264] 6 1564 5 9 5 9 [4] ++ search 185 [345264] 6 9340 4 8 5 9 [2]) ++ search 185 [345264] 6 17116 3 5 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1291]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1291_0, step_1291_1, step_1291_2, step_1291_3, step_1291_4, step_1291_5]

theorem empty_1291 : search 186 [345264] 5 1564 5 9 5 9 [4] = [] := by
  rw [shape_1291]
  rw [empty_1292, empty_1318, leaf_1374]
  rfl
