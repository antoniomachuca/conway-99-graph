import Conway.Z11Kernel
import Conway.Z11Kernel.L2054
import Conway.Z11Kernel.L2055
import Conway.Z11Kernel.E2056
import Conway.Z11Kernel.L2089
import Conway.Z11Kernel.L2090

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2053 : rowOpen [336194] 4 40 9 17 [8] = true := by
  decide +kernel

theorem step_2053_0 : step 0 [336194] 4 40 9 17 5 [8] = some (5, 40, 9, 17, 5, [8]) := by
  decide +kernel

theorem step_2053_1 : step 1 [336194] 4 40 9 17 5 [8] = some (5, 1336, 8, 16, 5, [7]) := by
  decide +kernel

theorem step_2053_2 : step 2 [336194] 4 40 9 17 5 [8] = some (5, 2632, 7, 13, 5, [6]) := by
  decide +kernel

theorem step_2053_3 : step 3 [336194] 4 40 9 17 5 [8] = some (5, 3928, 6, 8, 5, [5]) := by
  decide +kernel

theorem step_2053_4 : step 4 [336194] 4 40 9 17 5 [8] = some (5, 5224, 5, 1, 5, [4]) := by
  decide +kernel

theorem step_2053_5 : step 5 [336194] 4 40 9 17 5 [8] = none := by
  decide +kernel

theorem shape_2053 : search 187 [336194] 4 40 9 17 5 9 [8] =
    (((((search 186 [336194] 5 40 9 17 5 9 [8] ++ search 186 [336194] 5 1336 8 16 5 9 [7]) ++ search 186 [336194] 5 2632 7 13 5 9 [6]) ++ search 186 [336194] 5 3928 6 8 5 9 [5]) ++ search 186 [336194] 5 5224 5 1 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2053]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2053_0, step_2053_1, step_2053_2, step_2053_3, step_2053_4, step_2053_5]

theorem empty_2053 : search 187 [336194] 4 40 9 17 5 9 [8] = [] := by
  rw [shape_2053]
  rw [leaf_2054, leaf_2055, empty_2056, leaf_2089, leaf_2090]
  rfl
