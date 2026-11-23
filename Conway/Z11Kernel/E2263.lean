import Conway.Z11Kernel
import Conway.Z11Kernel.L2264
import Conway.Z11Kernel.E2265
import Conway.Z11Kernel.L2292

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2263 : rowOpen [336194] 5 4144 5 7 [3] = true := by
  decide +kernel

theorem step_2263_0 : step 0 [336194] 5 4144 5 7 5 [3] = some (6, 4144, 5, 7, 5, [3]) := by
  decide +kernel

theorem step_2263_1 : step 1 [336194] 5 4144 5 7 5 [3] = some (6, 11920, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_2263_2 : step 2 [336194] 5 4144 5 7 5 [3] = some (6, 19696, 3, 3, 5, [1]) := by
  decide +kernel

theorem step_2263_3 : step 3 [336194] 5 4144 5 7 5 [3] = none := by
  decide +kernel

theorem step_2263_4 : step 4 [336194] 5 4144 5 7 5 [3] = none := by
  decide +kernel

theorem step_2263_5 : step 5 [336194] 5 4144 5 7 5 [3] = none := by
  decide +kernel

theorem shape_2263 : search 186 [336194] 5 4144 5 7 5 9 [3] =
    (((((search 185 [336194] 6 4144 5 7 5 9 [3] ++ search 185 [336194] 6 11920 4 6 5 9 [2]) ++ search 185 [336194] 6 19696 3 3 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2263]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2263_0, step_2263_1, step_2263_2, step_2263_3, step_2263_4, step_2263_5]

theorem empty_2263 : search 186 [336194] 5 4144 5 7 5 9 [3] = [] := by
  rw [shape_2263]
  rw [leaf_2264, empty_2265, leaf_2292]
  rfl
