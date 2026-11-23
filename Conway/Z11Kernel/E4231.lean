import Conway.Z11Kernel
import Conway.Z11Kernel.L4232
import Conway.Z11Kernel.L4233
import Conway.Z11Kernel.L4234
import Conway.Z11Kernel.E4235

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4231 : rowOpen [2015584] 8 715826 3 9 [3] = true := by
  decide +kernel

theorem step_4231_0 : step 0 [2015584] 8 715826 3 9 5 [3] = some (9, 715826, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_4231_1 : step 1 [2015584] 8 715826 3 9 5 [3] = some (9, 2395442, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_4231_2 : step 2 [2015584] 8 715826 3 9 5 [3] = some (9, 4075058, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_4231_3 : step 3 [2015584] 8 715826 3 9 5 [3] = some (9, 5754674, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_4231_4 : step 4 [2015584] 8 715826 3 9 5 [3] = none := by
  decide +kernel

theorem step_4231_5 : step 5 [2015584] 8 715826 3 9 5 [3] = none := by
  decide +kernel

theorem shape_4231 : search 183 [2015584] 8 715826 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 715826 3 9 5 9 [3] ++ search 182 [2015584] 9 2395442 2 8 5 9 [2]) ++ search 182 [2015584] 9 4075058 1 5 5 9 [1]) ++ search 182 [2015584] 9 5754674 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4231]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4231_0, step_4231_1, step_4231_2, step_4231_3, step_4231_4, step_4231_5]

theorem empty_4231 : search 183 [2015584] 8 715826 3 9 5 9 [3] = [] := by
  rw [shape_4231]
  rw [leaf_4232, leaf_4233, leaf_4234, empty_4235]
  rfl
