import Conway.Z11Kernel
import Conway.Z11Kernel.L2152
import Conway.Z11Kernel.L2153
import Conway.Z11Kernel.E2154

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2151 : rowOpen [336194] 8 429232 2 4 [0] = true := by
  decide +kernel

theorem step_2151_0 : step 0 [336194] 8 429232 2 4 5 [0] = some (9, 429232, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2151_1 : step 1 [336194] 8 429232 2 4 5 [0] = some (9, 2108848, 1, 3, 5, [0]) := by
  decide +kernel

theorem step_2151_2 : step 2 [336194] 8 429232 2 4 5 [0] = some (9, 3788464, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2151_3 : step 3 [336194] 8 429232 2 4 5 [0] = none := by
  decide +kernel

theorem step_2151_4 : step 4 [336194] 8 429232 2 4 5 [0] = none := by
  decide +kernel

theorem step_2151_5 : step 5 [336194] 8 429232 2 4 5 [0] = none := by
  decide +kernel

theorem shape_2151 : search 183 [336194] 8 429232 2 4 5 9 [0] =
    (((((search 182 [336194] 9 429232 2 4 5 9 [0] ++ search 182 [336194] 9 2108848 1 3 5 9 [0]) ++ search 182 [336194] 9 3788464 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2151]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2151_0, step_2151_1, step_2151_2, step_2151_3, step_2151_4, step_2151_5]

theorem empty_2151 : search 183 [336194] 8 429232 2 4 5 9 [0] = [] := by
  rw [shape_2151]
  rw [leaf_2152, leaf_2153, empty_2154]
  rfl
