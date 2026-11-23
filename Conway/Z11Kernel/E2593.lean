import Conway.Z11Kernel
import Conway.Z11Kernel.L2594
import Conway.Z11Kernel.L2595
import Conway.Z11Kernel.E2596

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2593 : rowOpen [2015584] 8 719282 2 4 [2] = true := by
  decide +kernel

theorem step_2593_0 : step 0 [2015584] 8 719282 2 4 5 [2] = some (9, 719282, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_2593_1 : step 1 [2015584] 8 719282 2 4 5 [2] = some (9, 2398898, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_2593_2 : step 2 [2015584] 8 719282 2 4 5 [2] = some (9, 4078514, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2593_3 : step 3 [2015584] 8 719282 2 4 5 [2] = none := by
  decide +kernel

theorem step_2593_4 : step 4 [2015584] 8 719282 2 4 5 [2] = none := by
  decide +kernel

theorem step_2593_5 : step 5 [2015584] 8 719282 2 4 5 [2] = none := by
  decide +kernel

theorem shape_2593 : search 183 [2015584] 8 719282 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 719282 2 4 5 9 [2] ++ search 182 [2015584] 9 2398898 1 3 5 9 [1]) ++ search 182 [2015584] 9 4078514 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2593]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2593_0, step_2593_1, step_2593_2, step_2593_3, step_2593_4, step_2593_5]

theorem empty_2593 : search 183 [2015584] 8 719282 2 4 5 9 [2] = [] := by
  rw [shape_2593]
  rw [leaf_2594, leaf_2595, empty_2596]
  rfl
