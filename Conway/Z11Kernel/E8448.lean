import Conway.Z11Kernel
import Conway.Z11Kernel.L8449
import Conway.Z11Kernel.L8450
import Conway.Z11Kernel.L8451
import Conway.Z11Kernel.L8452
import Conway.Z11Kernel.L8453

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8448 : rowOpen [2015584, 3472634, 4589354] 4 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_8448_0 : step 0 [2015584, 3472634, 4589354] 4 55 9 23 5 [9, 17, 19] = some (5, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_8448_1 : step 1 [2015584, 3472634, 4589354] 4 55 9 23 5 [9, 17, 19] = some (5, 1351, 8, 22, 5, [8, 14, 18]) := by
  decide +kernel

theorem step_8448_2 : step 2 [2015584, 3472634, 4589354] 4 55 9 23 5 [9, 17, 19] = some (5, 2647, 7, 19, 5, [7, 11, 17]) := by
  decide +kernel

theorem step_8448_3 : step 3 [2015584, 3472634, 4589354] 4 55 9 23 5 [9, 17, 19] = some (5, 3943, 6, 14, 5, [6, 8, 16]) := by
  decide +kernel

theorem step_8448_4 : step 4 [2015584, 3472634, 4589354] 4 55 9 23 5 [9, 17, 19] = some (5, 5239, 5, 7, 5, [5, 5, 15]) := by
  decide +kernel

theorem step_8448_5 : step 5 [2015584, 3472634, 4589354] 4 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_8448 : search 172 [2015584, 3472634, 4589354] 4 55 9 23 5 9 [9, 17, 19] =
    (((((search 171 [2015584, 3472634, 4589354] 5 55 9 23 5 9 [9, 17, 19] ++ search 171 [2015584, 3472634, 4589354] 5 1351 8 22 5 9 [8, 14, 18]) ++ search 171 [2015584, 3472634, 4589354] 5 2647 7 19 5 9 [7, 11, 17]) ++ search 171 [2015584, 3472634, 4589354] 5 3943 6 14 5 9 [6, 8, 16]) ++ search 171 [2015584, 3472634, 4589354] 5 5239 5 7 5 9 [5, 5, 15]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8448]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8448_0, step_8448_1, step_8448_2, step_8448_3, step_8448_4, step_8448_5]

theorem empty_8448 : search 172 [2015584, 3472634, 4589354] 4 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_8448]
  rw [leaf_8449, leaf_8450, leaf_8451, leaf_8452, leaf_8453]
  rfl
