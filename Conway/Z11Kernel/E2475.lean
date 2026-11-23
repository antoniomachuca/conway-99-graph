import Conway.Z11Kernel
import Conway.Z11Kernel.L2476
import Conway.Z11Kernel.L2477
import Conway.Z11Kernel.E2478
import Conway.Z11Kernel.E2498

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2475 : rowOpen [2015584] 7 119234 5 13 [5] = true := by
  decide +kernel

theorem step_2475_0 : step 0 [2015584] 7 119234 5 13 5 [5] = some (8, 119234, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_2475_1 : step 1 [2015584] 7 119234 5 13 5 [5] = some (8, 399170, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_2475_2 : step 2 [2015584] 7 119234 5 13 5 [5] = some (8, 679106, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_2475_3 : step 3 [2015584] 7 119234 5 13 5 [5] = some (8, 959042, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_2475_4 : step 4 [2015584] 7 119234 5 13 5 [5] = none := by
  decide +kernel

theorem step_2475_5 : step 5 [2015584] 7 119234 5 13 5 [5] = none := by
  decide +kernel

theorem shape_2475 : search 184 [2015584] 7 119234 5 13 5 9 [5] =
    (((((search 183 [2015584] 8 119234 5 13 5 9 [5] ++ search 183 [2015584] 8 399170 4 12 5 9 [4]) ++ search 183 [2015584] 8 679106 3 9 5 9 [3]) ++ search 183 [2015584] 8 959042 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2475]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2475_0, step_2475_1, step_2475_2, step_2475_3, step_2475_4, step_2475_5]

theorem empty_2475 : search 184 [2015584] 7 119234 5 13 5 9 [5] = [] := by
  rw [shape_2475]
  rw [leaf_2476, leaf_2477, empty_2478, empty_2498]
  rfl
