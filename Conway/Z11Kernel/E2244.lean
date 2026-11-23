import Conway.Z11Kernel
import Conway.Z11Kernel.L2245
import Conway.Z11Kernel.L2246
import Conway.Z11Kernel.E2247

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2244 : rowOpen [336194] 8 111712 2 4 [0] = true := by
  decide +kernel

theorem step_2244_0 : step 0 [336194] 8 111712 2 4 5 [0] = some (9, 111712, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2244_1 : step 1 [336194] 8 111712 2 4 5 [0] = some (9, 1791328, 1, 3, 5, [0]) := by
  decide +kernel

theorem step_2244_2 : step 2 [336194] 8 111712 2 4 5 [0] = some (9, 3470944, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2244_3 : step 3 [336194] 8 111712 2 4 5 [0] = none := by
  decide +kernel

theorem step_2244_4 : step 4 [336194] 8 111712 2 4 5 [0] = none := by
  decide +kernel

theorem step_2244_5 : step 5 [336194] 8 111712 2 4 5 [0] = none := by
  decide +kernel

theorem shape_2244 : search 183 [336194] 8 111712 2 4 5 9 [0] =
    (((((search 182 [336194] 9 111712 2 4 5 9 [0] ++ search 182 [336194] 9 1791328 1 3 5 9 [0]) ++ search 182 [336194] 9 3470944 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2244]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2244_0, step_2244_1, step_2244_2, step_2244_3, step_2244_4, step_2244_5]

theorem empty_2244 : search 183 [336194] 8 111712 2 4 5 9 [0] = [] := by
  rw [shape_2244]
  rw [leaf_2245, leaf_2246, empty_2247]
  rfl
