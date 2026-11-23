import Conway.Z11Kernel
import Conway.Z11Kernel.L2024
import Conway.Z11Kernel.L2025
import Conway.Z11Kernel.L2026
import Conway.Z11Kernel.L2027
import Conway.Z11Kernel.L2028

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2023 : rowOpen [336194] 4 220 9 17 [8] = true := by
  decide +kernel

theorem step_2023_0 : step 0 [336194] 4 220 9 17 5 [8] = some (5, 220, 9, 17, 5, [8]) := by
  decide +kernel

theorem step_2023_1 : step 1 [336194] 4 220 9 17 5 [8] = some (5, 1516, 8, 16, 5, [7]) := by
  decide +kernel

theorem step_2023_2 : step 2 [336194] 4 220 9 17 5 [8] = some (5, 2812, 7, 13, 5, [6]) := by
  decide +kernel

theorem step_2023_3 : step 3 [336194] 4 220 9 17 5 [8] = some (5, 4108, 6, 8, 5, [5]) := by
  decide +kernel

theorem step_2023_4 : step 4 [336194] 4 220 9 17 5 [8] = some (5, 5404, 5, 1, 5, [4]) := by
  decide +kernel

theorem step_2023_5 : step 5 [336194] 4 220 9 17 5 [8] = none := by
  decide +kernel

theorem shape_2023 : search 187 [336194] 4 220 9 17 5 9 [8] =
    (((((search 186 [336194] 5 220 9 17 5 9 [8] ++ search 186 [336194] 5 1516 8 16 5 9 [7]) ++ search 186 [336194] 5 2812 7 13 5 9 [6]) ++ search 186 [336194] 5 4108 6 8 5 9 [5]) ++ search 186 [336194] 5 5404 5 1 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2023]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2023_0, step_2023_1, step_2023_2, step_2023_3, step_2023_4, step_2023_5]

theorem empty_2023 : search 187 [336194] 4 220 9 17 5 9 [8] = [] := by
  rw [shape_2023]
  rw [leaf_2024, leaf_2025, leaf_2026, leaf_2027, leaf_2028]
  rfl
