import Conway.Z11Kernel
import Conway.Z11Kernel.L2041
import Conway.Z11Kernel.E2042
import Conway.Z11Kernel.L2047
import Conway.Z11Kernel.L2048

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2040 : rowOpen [336194] 5 3028 6 10 [4] = true := by
  decide +kernel

theorem step_2040_0 : step 0 [336194] 5 3028 6 10 5 [4] = some (6, 3028, 6, 10, 5, [4]) := by
  decide +kernel

theorem step_2040_1 : step 1 [336194] 5 3028 6 10 5 [4] = some (6, 10804, 5, 9, 5, [3]) := by
  decide +kernel

theorem step_2040_2 : step 2 [336194] 5 3028 6 10 5 [4] = some (6, 18580, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_2040_3 : step 3 [336194] 5 3028 6 10 5 [4] = some (6, 26356, 3, 1, 5, [1]) := by
  decide +kernel

theorem step_2040_4 : step 4 [336194] 5 3028 6 10 5 [4] = none := by
  decide +kernel

theorem step_2040_5 : step 5 [336194] 5 3028 6 10 5 [4] = none := by
  decide +kernel

theorem shape_2040 : search 186 [336194] 5 3028 6 10 5 9 [4] =
    (((((search 185 [336194] 6 3028 6 10 5 9 [4] ++ search 185 [336194] 6 10804 5 9 5 9 [3]) ++ search 185 [336194] 6 18580 4 6 5 9 [2]) ++ search 185 [336194] 6 26356 3 1 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2040]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2040_0, step_2040_1, step_2040_2, step_2040_3, step_2040_4, step_2040_5]

theorem empty_2040 : search 186 [336194] 5 3028 6 10 5 9 [4] = [] := by
  rw [shape_2040]
  rw [leaf_2041, empty_2042, leaf_2047, leaf_2048]
  rfl
