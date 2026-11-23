import Conway.Z11Kernel
import Conway.Z11Kernel.L7275
import Conway.Z11Kernel.L7276
import Conway.Z11Kernel.L7277
import Conway.Z11Kernel.L7278
import Conway.Z11Kernel.L7279

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7274 : rowOpen [2015584, 5468474, 2593514] 4 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_7274_0 : step 0 [2015584, 5468474, 2593514] 4 55 9 23 5 [9, 17, 19] = some (5, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_7274_1 : step 1 [2015584, 5468474, 2593514] 4 55 9 23 5 [9, 17, 19] = some (5, 1351, 8, 22, 5, [8, 16, 16]) := by
  decide +kernel

theorem step_7274_2 : step 2 [2015584, 5468474, 2593514] 4 55 9 23 5 [9, 17, 19] = some (5, 2647, 7, 19, 5, [7, 15, 13]) := by
  decide +kernel

theorem step_7274_3 : step 3 [2015584, 5468474, 2593514] 4 55 9 23 5 [9, 17, 19] = some (5, 3943, 6, 14, 5, [6, 14, 10]) := by
  decide +kernel

theorem step_7274_4 : step 4 [2015584, 5468474, 2593514] 4 55 9 23 5 [9, 17, 19] = some (5, 5239, 5, 7, 5, [5, 13, 7]) := by
  decide +kernel

theorem step_7274_5 : step 5 [2015584, 5468474, 2593514] 4 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_7274 : search 172 [2015584, 5468474, 2593514] 4 55 9 23 5 9 [9, 17, 19] =
    (((((search 171 [2015584, 5468474, 2593514] 5 55 9 23 5 9 [9, 17, 19] ++ search 171 [2015584, 5468474, 2593514] 5 1351 8 22 5 9 [8, 16, 16]) ++ search 171 [2015584, 5468474, 2593514] 5 2647 7 19 5 9 [7, 15, 13]) ++ search 171 [2015584, 5468474, 2593514] 5 3943 6 14 5 9 [6, 14, 10]) ++ search 171 [2015584, 5468474, 2593514] 5 5239 5 7 5 9 [5, 13, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7274]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7274_0, step_7274_1, step_7274_2, step_7274_3, step_7274_4, step_7274_5]

theorem empty_7274 : search 172 [2015584, 5468474, 2593514] 4 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_7274]
  rw [leaf_7275, leaf_7276, leaf_7277, leaf_7278, leaf_7279]
  rfl
