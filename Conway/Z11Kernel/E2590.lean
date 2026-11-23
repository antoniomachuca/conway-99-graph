import Conway.Z11Kernel
import Conway.Z11Kernel.L2591
import Conway.Z11Kernel.L2592
import Conway.Z11Kernel.E2593

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2590 : rowOpen [2015584] 7 159410 4 8 [4] = true := by
  decide +kernel

theorem step_2590_0 : step 0 [2015584] 7 159410 4 8 5 [4] = some (8, 159410, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_2590_1 : step 1 [2015584] 7 159410 4 8 5 [4] = some (8, 439346, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_2590_2 : step 2 [2015584] 7 159410 4 8 5 [4] = some (8, 719282, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_2590_3 : step 3 [2015584] 7 159410 4 8 5 [4] = none := by
  decide +kernel

theorem step_2590_4 : step 4 [2015584] 7 159410 4 8 5 [4] = none := by
  decide +kernel

theorem step_2590_5 : step 5 [2015584] 7 159410 4 8 5 [4] = none := by
  decide +kernel

theorem shape_2590 : search 184 [2015584] 7 159410 4 8 5 9 [4] =
    (((((search 183 [2015584] 8 159410 4 8 5 9 [4] ++ search 183 [2015584] 8 439346 3 7 5 9 [3]) ++ search 183 [2015584] 8 719282 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2590]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2590_0, step_2590_1, step_2590_2, step_2590_3, step_2590_4, step_2590_5]

theorem empty_2590 : search 184 [2015584] 7 159410 4 8 5 9 [4] = [] := by
  rw [shape_2590]
  rw [leaf_2591, leaf_2592, empty_2593]
  rfl
