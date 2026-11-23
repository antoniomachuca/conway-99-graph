import Conway.Z11Kernel
import Conway.Z11Kernel.L2201
import Conway.Z11Kernel.L2202
import Conway.Z11Kernel.E2203

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2200 : rowOpen [336194] 8 656032 2 4 [0] = true := by
  decide +kernel

theorem step_2200_0 : step 0 [336194] 8 656032 2 4 5 [0] = some (9, 656032, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2200_1 : step 1 [336194] 8 656032 2 4 5 [0] = some (9, 2335648, 1, 3, 5, [0]) := by
  decide +kernel

theorem step_2200_2 : step 2 [336194] 8 656032 2 4 5 [0] = some (9, 4015264, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2200_3 : step 3 [336194] 8 656032 2 4 5 [0] = none := by
  decide +kernel

theorem step_2200_4 : step 4 [336194] 8 656032 2 4 5 [0] = none := by
  decide +kernel

theorem step_2200_5 : step 5 [336194] 8 656032 2 4 5 [0] = none := by
  decide +kernel

theorem shape_2200 : search 183 [336194] 8 656032 2 4 5 9 [0] =
    (((((search 182 [336194] 9 656032 2 4 5 9 [0] ++ search 182 [336194] 9 2335648 1 3 5 9 [0]) ++ search 182 [336194] 9 4015264 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2200]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2200_0, step_2200_1, step_2200_2, step_2200_3, step_2200_4, step_2200_5]

theorem empty_2200 : search 183 [336194] 8 656032 2 4 5 9 [0] = [] := by
  rw [shape_2200]
  rw [leaf_2201, leaf_2202, empty_2203]
  rfl
