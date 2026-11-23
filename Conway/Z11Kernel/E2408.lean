import Conway.Z11Kernel
import Conway.Z11Kernel.L2409
import Conway.Z11Kernel.L2410
import Conway.Z11Kernel.L2411
import Conway.Z11Kernel.E2412

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2408 : rowOpen [2015584] 8 951266 3 9 [3] = true := by
  decide +kernel

theorem step_2408_0 : step 0 [2015584] 8 951266 3 9 5 [3] = some (9, 951266, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_2408_1 : step 1 [2015584] 8 951266 3 9 5 [3] = some (9, 2630882, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_2408_2 : step 2 [2015584] 8 951266 3 9 5 [3] = some (9, 4310498, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_2408_3 : step 3 [2015584] 8 951266 3 9 5 [3] = some (9, 5990114, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2408_4 : step 4 [2015584] 8 951266 3 9 5 [3] = none := by
  decide +kernel

theorem step_2408_5 : step 5 [2015584] 8 951266 3 9 5 [3] = none := by
  decide +kernel

theorem shape_2408 : search 183 [2015584] 8 951266 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 951266 3 9 5 9 [3] ++ search 182 [2015584] 9 2630882 2 8 5 9 [2]) ++ search 182 [2015584] 9 4310498 1 5 5 9 [1]) ++ search 182 [2015584] 9 5990114 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2408]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2408_0, step_2408_1, step_2408_2, step_2408_3, step_2408_4, step_2408_5]

theorem empty_2408 : search 183 [2015584] 8 951266 3 9 5 9 [3] = [] := by
  rw [shape_2408]
  rw [leaf_2409, leaf_2410, leaf_2411, empty_2412]
  rfl
