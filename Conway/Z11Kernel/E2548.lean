import Conway.Z11Kernel
import Conway.Z11Kernel.L2549
import Conway.Z11Kernel.L2550
import Conway.Z11Kernel.E2551
import Conway.Z11Kernel.E2571

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2548 : rowOpen [2015584] 7 112754 5 13 [5] = true := by
  decide +kernel

theorem step_2548_0 : step 0 [2015584] 7 112754 5 13 5 [5] = some (8, 112754, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_2548_1 : step 1 [2015584] 7 112754 5 13 5 [5] = some (8, 392690, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_2548_2 : step 2 [2015584] 7 112754 5 13 5 [5] = some (8, 672626, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_2548_3 : step 3 [2015584] 7 112754 5 13 5 [5] = some (8, 952562, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_2548_4 : step 4 [2015584] 7 112754 5 13 5 [5] = none := by
  decide +kernel

theorem step_2548_5 : step 5 [2015584] 7 112754 5 13 5 [5] = none := by
  decide +kernel

theorem shape_2548 : search 184 [2015584] 7 112754 5 13 5 9 [5] =
    (((((search 183 [2015584] 8 112754 5 13 5 9 [5] ++ search 183 [2015584] 8 392690 4 12 5 9 [4]) ++ search 183 [2015584] 8 672626 3 9 5 9 [3]) ++ search 183 [2015584] 8 952562 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2548]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2548_0, step_2548_1, step_2548_2, step_2548_3, step_2548_4, step_2548_5]

theorem empty_2548 : search 184 [2015584] 7 112754 5 13 5 9 [5] = [] := by
  rw [shape_2548]
  rw [leaf_2549, leaf_2550, empty_2551, empty_2571]
  rfl
