import Conway.Z11Kernel
import Conway.Z11Kernel.E2244

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2243 : rowOpen [336194] 7 111712 2 4 [0] = true := by
  decide +kernel

theorem step_2243_0 : step 0 [336194] 7 111712 2 4 5 [0] = some (8, 111712, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2243_1 : step 1 [336194] 7 111712 2 4 5 [0] = none := by
  decide +kernel

theorem step_2243_2 : step 2 [336194] 7 111712 2 4 5 [0] = none := by
  decide +kernel

theorem step_2243_3 : step 3 [336194] 7 111712 2 4 5 [0] = none := by
  decide +kernel

theorem step_2243_4 : step 4 [336194] 7 111712 2 4 5 [0] = none := by
  decide +kernel

theorem step_2243_5 : step 5 [336194] 7 111712 2 4 5 [0] = none := by
  decide +kernel

theorem shape_2243 : search 184 [336194] 7 111712 2 4 5 9 [0] =
    (((((search 183 [336194] 8 111712 2 4 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2243]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2243_0, step_2243_1, step_2243_2, step_2243_3, step_2243_4, step_2243_5]

theorem empty_2243 : search 184 [336194] 7 111712 2 4 5 9 [0] = [] := by
  rw [shape_2243]
  rw [empty_2244]
  rfl
