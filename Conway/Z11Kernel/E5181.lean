import Conway.Z11Kernel
import Conway.Z11Kernel.L5182
import Conway.Z11Kernel.L5183
import Conway.Z11Kernel.E5184
import Conway.Z11Kernel.L5228
import Conway.Z11Kernel.E5229

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5181 : rowOpen [2015584] 7 57458 6 20 [6] = true := by
  decide +kernel

theorem step_5181_0 : step 0 [2015584] 7 57458 6 20 5 [6] = some (8, 57458, 6, 20, 5, [6]) := by
  decide +kernel

theorem step_5181_1 : step 1 [2015584] 7 57458 6 20 5 [6] = some (8, 337394, 5, 19, 5, [5]) := by
  decide +kernel

theorem step_5181_2 : step 2 [2015584] 7 57458 6 20 5 [6] = some (8, 617330, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_5181_3 : step 3 [2015584] 7 57458 6 20 5 [6] = some (8, 897266, 3, 11, 5, [3]) := by
  decide +kernel

theorem step_5181_4 : step 4 [2015584] 7 57458 6 20 5 [6] = some (8, 1177202, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_5181_5 : step 5 [2015584] 7 57458 6 20 5 [6] = none := by
  decide +kernel

theorem shape_5181 : search 184 [2015584] 7 57458 6 20 5 9 [6] =
    (((((search 183 [2015584] 8 57458 6 20 5 9 [6] ++ search 183 [2015584] 8 337394 5 19 5 9 [5]) ++ search 183 [2015584] 8 617330 4 16 5 9 [4]) ++ search 183 [2015584] 8 897266 3 11 5 9 [3]) ++ search 183 [2015584] 8 1177202 2 4 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5181]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5181_0, step_5181_1, step_5181_2, step_5181_3, step_5181_4, step_5181_5]

theorem empty_5181 : search 184 [2015584] 7 57458 6 20 5 9 [6] = [] := by
  rw [shape_5181]
  rw [leaf_5182, leaf_5183, empty_5184, leaf_5228, empty_5229]
  rfl
