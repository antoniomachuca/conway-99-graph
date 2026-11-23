import Conway.Z11Kernel
import Conway.Z11Kernel.L2303
import Conway.Z11Kernel.L2304
import Conway.Z11Kernel.L2305
import Conway.Z11Kernel.E2306

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2302 : rowOpen [336194] 8 336136 3 9 [0] = true := by
  decide +kernel

theorem step_2302_0 : step 0 [336194] 8 336136 3 9 5 [0] = some (9, 336136, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_2302_1 : step 1 [336194] 8 336136 3 9 5 [0] = some (9, 2015752, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_2302_2 : step 2 [336194] 8 336136 3 9 5 [0] = some (9, 3695368, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_2302_3 : step 3 [336194] 8 336136 3 9 5 [0] = some (9, 5374984, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2302_4 : step 4 [336194] 8 336136 3 9 5 [0] = none := by
  decide +kernel

theorem step_2302_5 : step 5 [336194] 8 336136 3 9 5 [0] = none := by
  decide +kernel

theorem shape_2302 : search 183 [336194] 8 336136 3 9 5 9 [0] =
    (((((search 182 [336194] 9 336136 3 9 5 9 [0] ++ search 182 [336194] 9 2015752 2 8 5 9 [0]) ++ search 182 [336194] 9 3695368 1 5 5 9 [0]) ++ search 182 [336194] 9 5374984 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2302]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2302_0, step_2302_1, step_2302_2, step_2302_3, step_2302_4, step_2302_5]

theorem empty_2302 : search 183 [336194] 8 336136 3 9 5 9 [0] = [] := by
  rw [shape_2302]
  rw [leaf_2303, leaf_2304, leaf_2305, empty_2306]
  rfl
