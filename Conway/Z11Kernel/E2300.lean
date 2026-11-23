import Conway.Z11Kernel
import Conway.Z11Kernel.L2301
import Conway.Z11Kernel.E2302

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2300 : rowOpen [336194] 7 56200 4 10 [1] = true := by
  decide +kernel

theorem step_2300_0 : step 0 [336194] 7 56200 4 10 5 [1] = some (8, 56200, 4, 10, 5, [1]) := by
  decide +kernel

theorem step_2300_1 : step 1 [336194] 7 56200 4 10 5 [1] = some (8, 336136, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_2300_2 : step 2 [336194] 7 56200 4 10 5 [1] = none := by
  decide +kernel

theorem step_2300_3 : step 3 [336194] 7 56200 4 10 5 [1] = none := by
  decide +kernel

theorem step_2300_4 : step 4 [336194] 7 56200 4 10 5 [1] = none := by
  decide +kernel

theorem step_2300_5 : step 5 [336194] 7 56200 4 10 5 [1] = none := by
  decide +kernel

theorem shape_2300 : search 184 [336194] 7 56200 4 10 5 9 [1] =
    (((((search 183 [336194] 8 56200 4 10 5 9 [1] ++ search 183 [336194] 8 336136 3 9 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2300]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2300_0, step_2300_1, step_2300_2, step_2300_3, step_2300_4, step_2300_5]

theorem empty_2300 : search 184 [336194] 7 56200 4 10 5 9 [1] = [] := by
  rw [shape_2300]
  rw [leaf_2301, empty_2302]
  rfl
