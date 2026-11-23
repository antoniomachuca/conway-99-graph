import Conway.Z11Kernel
import Conway.Z11Kernel.L7440
import Conway.Z11Kernel.L7441
import Conway.Z11Kernel.L7442
import Conway.Z11Kernel.E7443

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7439 : rowOpen [2015584, 2591354] 8 431786 3 9 [3, 3] = true := by
  decide +kernel

theorem step_7439_0 : step 0 [2015584, 2591354] 8 431786 3 9 5 [3, 3] = some (9, 431786, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_7439_1 : step 1 [2015584, 2591354] 8 431786 3 9 5 [3, 3] = some (9, 2111402, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_7439_2 : step 2 [2015584, 2591354] 8 431786 3 9 5 [3, 3] = some (9, 3791018, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_7439_3 : step 3 [2015584, 2591354] 8 431786 3 9 5 [3, 3] = some (9, 5470634, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_7439_4 : step 4 [2015584, 2591354] 8 431786 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_7439_5 : step 5 [2015584, 2591354] 8 431786 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_7439 : search 175 [2015584, 2591354] 8 431786 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2591354] 9 431786 3 9 5 9 [3, 3] ++ search 174 [2015584, 2591354] 9 2111402 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2591354] 9 3791018 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2591354] 9 5470634 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7439]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7439_0, step_7439_1, step_7439_2, step_7439_3, step_7439_4, step_7439_5]

theorem empty_7439 : search 175 [2015584, 2591354] 8 431786 3 9 5 9 [3, 3] = [] := by
  rw [shape_7439]
  rw [leaf_7440, leaf_7441, leaf_7442, empty_7443]
  rfl
