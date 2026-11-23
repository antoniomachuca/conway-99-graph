import Conway.Z11Kernel
import Conway.Z11Kernel.L2198
import Conway.Z11Kernel.L2199
import Conway.Z11Kernel.E2200

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2197 : rowOpen [336194] 7 96160 4 8 [2] = true := by
  decide +kernel

theorem step_2197_0 : step 0 [336194] 7 96160 4 8 5 [2] = some (8, 96160, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_2197_1 : step 1 [336194] 7 96160 4 8 5 [2] = some (8, 376096, 3, 7, 5, [1]) := by
  decide +kernel

theorem step_2197_2 : step 2 [336194] 7 96160 4 8 5 [2] = some (8, 656032, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2197_3 : step 3 [336194] 7 96160 4 8 5 [2] = none := by
  decide +kernel

theorem step_2197_4 : step 4 [336194] 7 96160 4 8 5 [2] = none := by
  decide +kernel

theorem step_2197_5 : step 5 [336194] 7 96160 4 8 5 [2] = none := by
  decide +kernel

theorem shape_2197 : search 184 [336194] 7 96160 4 8 5 9 [2] =
    (((((search 183 [336194] 8 96160 4 8 5 9 [2] ++ search 183 [336194] 8 376096 3 7 5 9 [1]) ++ search 183 [336194] 8 656032 2 4 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2197]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2197_0, step_2197_1, step_2197_2, step_2197_3, step_2197_4, step_2197_5]

theorem empty_2197 : search 184 [336194] 7 96160 4 8 5 9 [2] = [] := by
  rw [shape_2197]
  rw [leaf_2198, leaf_2199, empty_2200]
  rfl
