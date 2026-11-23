import Conway.Z11Kernel
import Conway.Z11Kernel.E2092
import Conway.Z11Kernel.E2122
import Conway.Z11Kernel.E2193
import Conway.Z11Kernel.E2263
import Conway.Z11Kernel.L2293

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2091 : rowOpen [336194] 4 256 8 16 [6] = true := by
  decide +kernel

theorem step_2091_0 : step 0 [336194] 4 256 8 16 5 [6] = some (5, 256, 8, 16, 5, [6]) := by
  decide +kernel

theorem step_2091_1 : step 1 [336194] 4 256 8 16 5 [6] = some (5, 1552, 7, 15, 5, [5]) := by
  decide +kernel

theorem step_2091_2 : step 2 [336194] 4 256 8 16 5 [6] = some (5, 2848, 6, 12, 5, [4]) := by
  decide +kernel

theorem step_2091_3 : step 3 [336194] 4 256 8 16 5 [6] = some (5, 4144, 5, 7, 5, [3]) := by
  decide +kernel

theorem step_2091_4 : step 4 [336194] 4 256 8 16 5 [6] = some (5, 5440, 4, 0, 5, [2]) := by
  decide +kernel

theorem step_2091_5 : step 5 [336194] 4 256 8 16 5 [6] = none := by
  decide +kernel

theorem shape_2091 : search 187 [336194] 4 256 8 16 5 9 [6] =
    (((((search 186 [336194] 5 256 8 16 5 9 [6] ++ search 186 [336194] 5 1552 7 15 5 9 [5]) ++ search 186 [336194] 5 2848 6 12 5 9 [4]) ++ search 186 [336194] 5 4144 5 7 5 9 [3]) ++ search 186 [336194] 5 5440 4 0 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2091]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2091_0, step_2091_1, step_2091_2, step_2091_3, step_2091_4, step_2091_5]

theorem empty_2091 : search 187 [336194] 4 256 8 16 5 9 [6] = [] := by
  rw [shape_2091]
  rw [empty_2092, empty_2122, empty_2193, empty_2263, leaf_2293]
  rfl
