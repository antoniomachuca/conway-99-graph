import Conway.Z11Kernel
import Conway.Z11Kernel.E2799
import Conway.Z11Kernel.L2815
import Conway.Z11Kernel.L2816

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2798 : rowOpen [2015584, 4122794] 6 20090 4 8 [4, 8] = true := by
  decide +kernel

theorem step_2798_0 : step 0 [2015584, 4122794] 6 20090 4 8 5 [4, 8] = some (7, 20090, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_2798_1 : step 1 [2015584, 4122794] 6 20090 4 8 5 [4, 8] = some (7, 66746, 3, 7, 5, [3, 4]) := by
  decide +kernel

theorem step_2798_2 : step 2 [2015584, 4122794] 6 20090 4 8 5 [4, 8] = some (7, 113402, 2, 4, 5, [2, 0]) := by
  decide +kernel

theorem step_2798_3 : step 3 [2015584, 4122794] 6 20090 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_2798_4 : step 4 [2015584, 4122794] 6 20090 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_2798_5 : step 5 [2015584, 4122794] 6 20090 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_2798 : search 177 [2015584, 4122794] 6 20090 4 8 5 9 [4, 8] =
    (((((search 176 [2015584, 4122794] 7 20090 4 8 5 9 [4, 8] ++ search 176 [2015584, 4122794] 7 66746 3 7 5 9 [3, 4]) ++ search 176 [2015584, 4122794] 7 113402 2 4 5 9 [2, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2798]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2798_0, step_2798_1, step_2798_2, step_2798_3, step_2798_4, step_2798_5]

theorem empty_2798 : search 177 [2015584, 4122794] 6 20090 4 8 5 9 [4, 8] = [] := by
  rw [shape_2798]
  rw [empty_2799, leaf_2815, leaf_2816]
  rfl
