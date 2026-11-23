import Conway.Z11Kernel
import Conway.Z11Kernel.L8067
import Conway.Z11Kernel.L8068
import Conway.Z11Kernel.E8069

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8066 : rowOpen [2015584, 3479114] 8 1223642 2 4 [2, 4] = true := by
  decide +kernel

theorem step_8066_0 : step 0 [2015584, 3479114] 8 1223642 2 4 5 [2, 4] = some (9, 1223642, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_8066_1 : step 1 [2015584, 3479114] 8 1223642 2 4 5 [2, 4] = some (9, 2903258, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_8066_2 : step 2 [2015584, 3479114] 8 1223642 2 4 5 [2, 4] = some (9, 4582874, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_8066_3 : step 3 [2015584, 3479114] 8 1223642 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_8066_4 : step 4 [2015584, 3479114] 8 1223642 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_8066_5 : step 5 [2015584, 3479114] 8 1223642 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_8066 : search 175 [2015584, 3479114] 8 1223642 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 3479114] 9 1223642 2 4 5 9 [2, 4] ++ search 174 [2015584, 3479114] 9 2903258 1 3 5 9 [1, 2]) ++ search 174 [2015584, 3479114] 9 4582874 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8066]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8066_0, step_8066_1, step_8066_2, step_8066_3, step_8066_4, step_8066_5]

theorem empty_8066 : search 175 [2015584, 3479114] 8 1223642 2 4 5 9 [2, 4] = [] := by
  rw [shape_8066]
  rw [leaf_8067, leaf_8068, empty_8069]
  rfl
