import Conway.Z11Kernel
import Conway.Z11Kernel.L2479
import Conway.Z11Kernel.L2480
import Conway.Z11Kernel.L2481
import Conway.Z11Kernel.E2482

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2478 : rowOpen [2015584] 8 679106 3 9 [3] = true := by
  decide +kernel

theorem step_2478_0 : step 0 [2015584] 8 679106 3 9 5 [3] = some (9, 679106, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_2478_1 : step 1 [2015584] 8 679106 3 9 5 [3] = some (9, 2358722, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_2478_2 : step 2 [2015584] 8 679106 3 9 5 [3] = some (9, 4038338, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_2478_3 : step 3 [2015584] 8 679106 3 9 5 [3] = some (9, 5717954, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2478_4 : step 4 [2015584] 8 679106 3 9 5 [3] = none := by
  decide +kernel

theorem step_2478_5 : step 5 [2015584] 8 679106 3 9 5 [3] = none := by
  decide +kernel

theorem shape_2478 : search 183 [2015584] 8 679106 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 679106 3 9 5 9 [3] ++ search 182 [2015584] 9 2358722 2 8 5 9 [2]) ++ search 182 [2015584] 9 4038338 1 5 5 9 [1]) ++ search 182 [2015584] 9 5717954 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2478]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2478_0, step_2478_1, step_2478_2, step_2478_3, step_2478_4, step_2478_5]

theorem empty_2478 : search 183 [2015584] 8 679106 3 9 5 9 [3] = [] := by
  rw [shape_2478]
  rw [leaf_2479, leaf_2480, leaf_2481, empty_2482]
  rfl
