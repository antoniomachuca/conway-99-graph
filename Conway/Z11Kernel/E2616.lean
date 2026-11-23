import Conway.Z11Kernel
import Conway.Z11Kernel.L2617
import Conway.Z11Kernel.L2618
import Conway.Z11Kernel.E2619

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2616 : rowOpen [2015584] 7 120530 4 8 [4] = true := by
  decide +kernel

theorem step_2616_0 : step 0 [2015584] 7 120530 4 8 5 [4] = some (8, 120530, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_2616_1 : step 1 [2015584] 7 120530 4 8 5 [4] = some (8, 400466, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_2616_2 : step 2 [2015584] 7 120530 4 8 5 [4] = some (8, 680402, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_2616_3 : step 3 [2015584] 7 120530 4 8 5 [4] = none := by
  decide +kernel

theorem step_2616_4 : step 4 [2015584] 7 120530 4 8 5 [4] = none := by
  decide +kernel

theorem step_2616_5 : step 5 [2015584] 7 120530 4 8 5 [4] = none := by
  decide +kernel

theorem shape_2616 : search 184 [2015584] 7 120530 4 8 5 9 [4] =
    (((((search 183 [2015584] 8 120530 4 8 5 9 [4] ++ search 183 [2015584] 8 400466 3 7 5 9 [3]) ++ search 183 [2015584] 8 680402 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2616]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2616_0, step_2616_1, step_2616_2, step_2616_3, step_2616_4, step_2616_5]

theorem empty_2616 : search 184 [2015584] 7 120530 4 8 5 9 [4] = [] := by
  rw [shape_2616]
  rw [leaf_2617, leaf_2618, empty_2619]
  rfl
