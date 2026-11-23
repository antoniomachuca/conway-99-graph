import Conway.Z11Kernel
import Conway.Z11Kernel.L4371
import Conway.Z11Kernel.L4372
import Conway.Z11Kernel.E4373

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4370 : rowOpen [2015584] 8 956882 2 4 [2] = true := by
  decide +kernel

theorem step_4370_0 : step 0 [2015584] 8 956882 2 4 5 [2] = some (9, 956882, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_4370_1 : step 1 [2015584] 8 956882 2 4 5 [2] = some (9, 2636498, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_4370_2 : step 2 [2015584] 8 956882 2 4 5 [2] = some (9, 4316114, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_4370_3 : step 3 [2015584] 8 956882 2 4 5 [2] = none := by
  decide +kernel

theorem step_4370_4 : step 4 [2015584] 8 956882 2 4 5 [2] = none := by
  decide +kernel

theorem step_4370_5 : step 5 [2015584] 8 956882 2 4 5 [2] = none := by
  decide +kernel

theorem shape_4370 : search 183 [2015584] 8 956882 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 956882 2 4 5 9 [2] ++ search 182 [2015584] 9 2636498 1 3 5 9 [1]) ++ search 182 [2015584] 9 4316114 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4370]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4370_0, step_4370_1, step_4370_2, step_4370_3, step_4370_4, step_4370_5]

theorem empty_4370 : search 183 [2015584] 8 956882 2 4 5 9 [2] = [] := by
  rw [shape_4370]
  rw [leaf_4371, leaf_4372, empty_4373]
  rfl
