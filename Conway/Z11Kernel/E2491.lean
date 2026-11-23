import Conway.Z11Kernel
import Conway.Z11Kernel.L2492
import Conway.Z11Kernel.L2493
import Conway.Z11Kernel.L2494
import Conway.Z11Kernel.L2495
import Conway.Z11Kernel.L2496

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2491 : rowOpen [2015584, 5717954] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_2491_0 : step 0 [2015584, 5717954] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_2491_1 : step 1 [2015584, 5717954] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 18]) := by
  decide +kernel

theorem step_2491_2 : step 2 [2015584, 5717954] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 18]) := by
  decide +kernel

theorem step_2491_3 : step 3 [2015584, 5717954] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 18]) := by
  decide +kernel

theorem step_2491_4 : step 4 [2015584, 5717954] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 18]) := by
  decide +kernel

theorem step_2491_5 : step 5 [2015584, 5717954] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_2491 : search 180 [2015584, 5717954] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 5717954] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 5717954] 4 290 9 23 5 9 [7, 18]) ++ search 179 [2015584, 5717954] 4 506 8 20 5 9 [6, 18]) ++ search 179 [2015584, 5717954] 4 722 7 15 5 9 [5, 18]) ++ search 179 [2015584, 5717954] 4 938 6 8 5 9 [4, 18]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2491]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2491_0, step_2491_1, step_2491_2, step_2491_3, step_2491_4, step_2491_5]

theorem empty_2491 : search 180 [2015584, 5717954] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_2491]
  rw [leaf_2492, leaf_2493, leaf_2494, leaf_2495, leaf_2496]
  rfl
