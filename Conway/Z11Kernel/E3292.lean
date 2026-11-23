import Conway.Z11Kernel
import Conway.Z11Kernel.L3293
import Conway.Z11Kernel.E3294
import Conway.Z11Kernel.L3343
import Conway.Z11Kernel.L3344
import Conway.Z11Kernel.E3345

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3292 : rowOpen [2015584] 7 111674 5 17 [5] = true := by
  decide +kernel

theorem step_3292_0 : step 0 [2015584] 7 111674 5 17 5 [5] = some (8, 111674, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_3292_1 : step 1 [2015584] 7 111674 5 17 5 [5] = some (8, 391610, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_3292_2 : step 2 [2015584] 7 111674 5 17 5 [5] = some (8, 671546, 3, 13, 5, [3]) := by
  decide +kernel

theorem step_3292_3 : step 3 [2015584] 7 111674 5 17 5 [5] = some (8, 951482, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_3292_4 : step 4 [2015584] 7 111674 5 17 5 [5] = some (8, 1231418, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_3292_5 : step 5 [2015584] 7 111674 5 17 5 [5] = none := by
  decide +kernel

theorem shape_3292 : search 184 [2015584] 7 111674 5 17 5 9 [5] =
    (((((search 183 [2015584] 8 111674 5 17 5 9 [5] ++ search 183 [2015584] 8 391610 4 16 5 9 [4]) ++ search 183 [2015584] 8 671546 3 13 5 9 [3]) ++ search 183 [2015584] 8 951482 2 8 5 9 [2]) ++ search 183 [2015584] 8 1231418 1 1 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3292]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3292_0, step_3292_1, step_3292_2, step_3292_3, step_3292_4, step_3292_5]

theorem empty_3292 : search 184 [2015584] 7 111674 5 17 5 9 [5] = [] := by
  rw [shape_3292]
  rw [leaf_3293, empty_3294, leaf_3343, leaf_3344, empty_3345]
  rfl
