import Conway.Z11Kernel
import Conway.Z11Kernel.L6386
import Conway.Z11Kernel.L6387
import Conway.Z11Kernel.L6388
import Conway.Z11Kernel.E6389

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6385 : rowOpen [2015584] 8 113186 3 9 [3] = true := by
  decide +kernel

theorem step_6385_0 : step 0 [2015584] 8 113186 3 9 5 [3] = some (9, 113186, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_6385_1 : step 1 [2015584] 8 113186 3 9 5 [3] = some (9, 1792802, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_6385_2 : step 2 [2015584] 8 113186 3 9 5 [3] = some (9, 3472418, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_6385_3 : step 3 [2015584] 8 113186 3 9 5 [3] = some (9, 5152034, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6385_4 : step 4 [2015584] 8 113186 3 9 5 [3] = none := by
  decide +kernel

theorem step_6385_5 : step 5 [2015584] 8 113186 3 9 5 [3] = none := by
  decide +kernel

theorem shape_6385 : search 183 [2015584] 8 113186 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 113186 3 9 5 9 [3] ++ search 182 [2015584] 9 1792802 2 8 5 9 [2]) ++ search 182 [2015584] 9 3472418 1 5 5 9 [1]) ++ search 182 [2015584] 9 5152034 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6385]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6385_0, step_6385_1, step_6385_2, step_6385_3, step_6385_4, step_6385_5]

theorem empty_6385 : search 183 [2015584] 8 113186 3 9 5 9 [3] = [] := by
  rw [shape_6385]
  rw [leaf_6386, leaf_6387, leaf_6388, empty_6389]
  rfl
