import Conway.Z11Kernel
import Conway.Z11Kernel.L8201
import Conway.Z11Kernel.L8202
import Conway.Z11Kernel.L8203
import Conway.Z11Kernel.E8204

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8200 : rowOpen [2015584] 8 338906 3 9 [3] = true := by
  decide +kernel

theorem step_8200_0 : step 0 [2015584] 8 338906 3 9 5 [3] = some (9, 338906, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_8200_1 : step 1 [2015584] 8 338906 3 9 5 [3] = some (9, 2018522, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_8200_2 : step 2 [2015584] 8 338906 3 9 5 [3] = some (9, 3698138, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_8200_3 : step 3 [2015584] 8 338906 3 9 5 [3] = some (9, 5377754, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_8200_4 : step 4 [2015584] 8 338906 3 9 5 [3] = none := by
  decide +kernel

theorem step_8200_5 : step 5 [2015584] 8 338906 3 9 5 [3] = none := by
  decide +kernel

theorem shape_8200 : search 183 [2015584] 8 338906 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 338906 3 9 5 9 [3] ++ search 182 [2015584] 9 2018522 2 8 5 9 [2]) ++ search 182 [2015584] 9 3698138 1 5 5 9 [1]) ++ search 182 [2015584] 9 5377754 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8200]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8200_0, step_8200_1, step_8200_2, step_8200_3, step_8200_4, step_8200_5]

theorem empty_8200 : search 183 [2015584] 8 338906 3 9 5 9 [3] = [] := by
  rw [shape_8200]
  rw [leaf_8201, leaf_8202, leaf_8203, empty_8204]
  rfl
