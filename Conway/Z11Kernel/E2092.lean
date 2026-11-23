import Conway.Z11Kernel
import Conway.Z11Kernel.L2093
import Conway.Z11Kernel.L2094
import Conway.Z11Kernel.E2095
import Conway.Z11Kernel.L2120
import Conway.Z11Kernel.L2121

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2092 : rowOpen [336194] 5 256 8 16 [6] = true := by
  decide +kernel

theorem step_2092_0 : step 0 [336194] 5 256 8 16 5 [6] = some (6, 256, 8, 16, 5, [6]) := by
  decide +kernel

theorem step_2092_1 : step 1 [336194] 5 256 8 16 5 [6] = some (6, 8032, 7, 15, 5, [5]) := by
  decide +kernel

theorem step_2092_2 : step 2 [336194] 5 256 8 16 5 [6] = some (6, 15808, 6, 12, 5, [4]) := by
  decide +kernel

theorem step_2092_3 : step 3 [336194] 5 256 8 16 5 [6] = some (6, 23584, 5, 7, 5, [3]) := by
  decide +kernel

theorem step_2092_4 : step 4 [336194] 5 256 8 16 5 [6] = some (6, 31360, 4, 0, 5, [2]) := by
  decide +kernel

theorem step_2092_5 : step 5 [336194] 5 256 8 16 5 [6] = none := by
  decide +kernel

theorem shape_2092 : search 186 [336194] 5 256 8 16 5 9 [6] =
    (((((search 185 [336194] 6 256 8 16 5 9 [6] ++ search 185 [336194] 6 8032 7 15 5 9 [5]) ++ search 185 [336194] 6 15808 6 12 5 9 [4]) ++ search 185 [336194] 6 23584 5 7 5 9 [3]) ++ search 185 [336194] 6 31360 4 0 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2092]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2092_0, step_2092_1, step_2092_2, step_2092_3, step_2092_4, step_2092_5]

theorem empty_2092 : search 186 [336194] 5 256 8 16 5 9 [6] = [] := by
  rw [shape_2092]
  rw [leaf_2093, leaf_2094, empty_2095, leaf_2120, leaf_2121]
  rfl
