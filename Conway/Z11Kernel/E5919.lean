import Conway.Z11Kernel
import Conway.Z11Kernel.L5920
import Conway.Z11Kernel.L5921
import Conway.Z11Kernel.L5922
import Conway.Z11Kernel.L5923
import Conway.Z11Kernel.E5924

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5919 : rowOpen [2015584, 3525554] 7 57458 6 20 [6, 4] = true := by
  decide +kernel

theorem step_5919_0 : step 0 [2015584, 3525554] 7 57458 6 20 5 [6, 4] = some (8, 57458, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_5919_1 : step 1 [2015584, 3525554] 7 57458 6 20 5 [6, 4] = some (8, 337394, 5, 19, 5, [5, 4]) := by
  decide +kernel

theorem step_5919_2 : step 2 [2015584, 3525554] 7 57458 6 20 5 [6, 4] = some (8, 617330, 4, 16, 5, [4, 4]) := by
  decide +kernel

theorem step_5919_3 : step 3 [2015584, 3525554] 7 57458 6 20 5 [6, 4] = some (8, 897266, 3, 11, 5, [3, 4]) := by
  decide +kernel

theorem step_5919_4 : step 4 [2015584, 3525554] 7 57458 6 20 5 [6, 4] = some (8, 1177202, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_5919_5 : step 5 [2015584, 3525554] 7 57458 6 20 5 [6, 4] = none := by
  decide +kernel

theorem shape_5919 : search 176 [2015584, 3525554] 7 57458 6 20 5 9 [6, 4] =
    (((((search 175 [2015584, 3525554] 8 57458 6 20 5 9 [6, 4] ++ search 175 [2015584, 3525554] 8 337394 5 19 5 9 [5, 4]) ++ search 175 [2015584, 3525554] 8 617330 4 16 5 9 [4, 4]) ++ search 175 [2015584, 3525554] 8 897266 3 11 5 9 [3, 4]) ++ search 175 [2015584, 3525554] 8 1177202 2 4 5 9 [2, 4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5919]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5919_0, step_5919_1, step_5919_2, step_5919_3, step_5919_4, step_5919_5]

theorem empty_5919 : search 176 [2015584, 3525554] 7 57458 6 20 5 9 [6, 4] = [] := by
  rw [shape_5919]
  rw [leaf_5920, leaf_5921, leaf_5922, leaf_5923, empty_5924]
  rfl
