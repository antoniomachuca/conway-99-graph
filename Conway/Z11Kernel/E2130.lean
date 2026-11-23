import Conway.Z11Kernel
import Conway.Z11Kernel.L2131
import Conway.Z11Kernel.L2132
import Conway.Z11Kernel.E2133

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2130 : rowOpen [336194] 8 895792 2 4 [0] = true := by
  decide +kernel

theorem step_2130_0 : step 0 [336194] 8 895792 2 4 5 [0] = some (9, 895792, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2130_1 : step 1 [336194] 8 895792 2 4 5 [0] = some (9, 2575408, 1, 3, 5, [0]) := by
  decide +kernel

theorem step_2130_2 : step 2 [336194] 8 895792 2 4 5 [0] = some (9, 4255024, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2130_3 : step 3 [336194] 8 895792 2 4 5 [0] = none := by
  decide +kernel

theorem step_2130_4 : step 4 [336194] 8 895792 2 4 5 [0] = none := by
  decide +kernel

theorem step_2130_5 : step 5 [336194] 8 895792 2 4 5 [0] = none := by
  decide +kernel

theorem shape_2130 : search 183 [336194] 8 895792 2 4 5 9 [0] =
    (((((search 182 [336194] 9 895792 2 4 5 9 [0] ++ search 182 [336194] 9 2575408 1 3 5 9 [0]) ++ search 182 [336194] 9 4255024 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2130]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2130_0, step_2130_1, step_2130_2, step_2130_3, step_2130_4, step_2130_5]

theorem empty_2130 : search 183 [336194] 8 895792 2 4 5 9 [0] = [] := by
  rw [shape_2130]
  rw [leaf_2131, leaf_2132, empty_2133]
  rfl
