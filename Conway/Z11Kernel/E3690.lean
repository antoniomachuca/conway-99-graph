import Conway.Z11Kernel
import Conway.Z11Kernel.L3691
import Conway.Z11Kernel.L3692
import Conway.Z11Kernel.L3693
import Conway.Z11Kernel.E3694

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3690 : rowOpen [2015584] 8 431786 3 9 [3] = true := by
  decide +kernel

theorem step_3690_0 : step 0 [2015584] 8 431786 3 9 5 [3] = some (9, 431786, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_3690_1 : step 1 [2015584] 8 431786 3 9 5 [3] = some (9, 2111402, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_3690_2 : step 2 [2015584] 8 431786 3 9 5 [3] = some (9, 3791018, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_3690_3 : step 3 [2015584] 8 431786 3 9 5 [3] = some (9, 5470634, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_3690_4 : step 4 [2015584] 8 431786 3 9 5 [3] = none := by
  decide +kernel

theorem step_3690_5 : step 5 [2015584] 8 431786 3 9 5 [3] = none := by
  decide +kernel

theorem shape_3690 : search 183 [2015584] 8 431786 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 431786 3 9 5 9 [3] ++ search 182 [2015584] 9 2111402 2 8 5 9 [2]) ++ search 182 [2015584] 9 3791018 1 5 5 9 [1]) ++ search 182 [2015584] 9 5470634 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3690]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3690_0, step_3690_1, step_3690_2, step_3690_3, step_3690_4, step_3690_5]

theorem empty_3690 : search 183 [2015584] 8 431786 3 9 5 9 [3] = [] := by
  rw [shape_3690]
  rw [leaf_3691, leaf_3692, leaf_3693, empty_3694]
  rfl
