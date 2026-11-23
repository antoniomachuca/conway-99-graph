import Conway.Z11Kernel
import Conway.Z11Kernel.L1293
import Conway.Z11Kernel.L1294
import Conway.Z11Kernel.E1295
import Conway.Z11Kernel.L1317

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1292 : rowOpen [345264] 6 1564 5 9 [4] = true := by
  decide +kernel

theorem step_1292_0 : step 0 [345264] 6 1564 5 9 5 [4] = some (7, 1564, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_1292_1 : step 1 [345264] 6 1564 5 9 5 [4] = some (7, 48220, 4, 8, 5, [3]) := by
  decide +kernel

theorem step_1292_2 : step 2 [345264] 6 1564 5 9 5 [4] = some (7, 94876, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_1292_3 : step 3 [345264] 6 1564 5 9 5 [4] = some (7, 141532, 2, 0, 5, [1]) := by
  decide +kernel

theorem step_1292_4 : step 4 [345264] 6 1564 5 9 5 [4] = none := by
  decide +kernel

theorem step_1292_5 : step 5 [345264] 6 1564 5 9 5 [4] = none := by
  decide +kernel

theorem shape_1292 : search 185 [345264] 6 1564 5 9 5 9 [4] =
    (((((search 184 [345264] 7 1564 5 9 5 9 [4] ++ search 184 [345264] 7 48220 4 8 5 9 [3]) ++ search 184 [345264] 7 94876 3 5 5 9 [2]) ++ search 184 [345264] 7 141532 2 0 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1292]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1292_0, step_1292_1, step_1292_2, step_1292_3, step_1292_4, step_1292_5]

theorem empty_1292 : search 185 [345264] 6 1564 5 9 5 9 [4] = [] := by
  rw [shape_1292]
  rw [leaf_1293, leaf_1294, empty_1295, leaf_1317]
  rfl
