import Conway.Z11Kernel
import Conway.Z11Kernel.L2499
import Conway.Z11Kernel.L2500
import Conway.Z11Kernel.E2501

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2498 : rowOpen [2015584] 8 959042 2 4 [2] = true := by
  decide +kernel

theorem step_2498_0 : step 0 [2015584] 8 959042 2 4 5 [2] = some (9, 959042, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_2498_1 : step 1 [2015584] 8 959042 2 4 5 [2] = some (9, 2638658, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_2498_2 : step 2 [2015584] 8 959042 2 4 5 [2] = some (9, 4318274, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2498_3 : step 3 [2015584] 8 959042 2 4 5 [2] = none := by
  decide +kernel

theorem step_2498_4 : step 4 [2015584] 8 959042 2 4 5 [2] = none := by
  decide +kernel

theorem step_2498_5 : step 5 [2015584] 8 959042 2 4 5 [2] = none := by
  decide +kernel

theorem shape_2498 : search 183 [2015584] 8 959042 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 959042 2 4 5 9 [2] ++ search 182 [2015584] 9 2638658 1 3 5 9 [1]) ++ search 182 [2015584] 9 4318274 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2498]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2498_0, step_2498_1, step_2498_2, step_2498_3, step_2498_4, step_2498_5]

theorem empty_2498 : search 183 [2015584] 8 959042 2 4 5 9 [2] = [] := by
  rw [shape_2498]
  rw [leaf_2499, leaf_2500, empty_2501]
  rfl
