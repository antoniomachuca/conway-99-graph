import Conway.Z11Kernel
import Conway.Z11Kernel.L4017
import Conway.Z11Kernel.L4018
import Conway.Z11Kernel.L4019
import Conway.Z11Kernel.L4020
import Conway.Z11Kernel.L4021

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4016 : rowOpen [2015584, 4025594] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_4016_0 : step 0 [2015584, 4025594] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_4016_1 : step 1 [2015584, 4025594] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 17]) := by
  decide +kernel

theorem step_4016_2 : step 2 [2015584, 4025594] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 16]) := by
  decide +kernel

theorem step_4016_3 : step 3 [2015584, 4025594] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 15]) := by
  decide +kernel

theorem step_4016_4 : step 4 [2015584, 4025594] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 14]) := by
  decide +kernel

theorem step_4016_5 : step 5 [2015584, 4025594] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_4016 : search 180 [2015584, 4025594] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 4025594] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 4025594] 4 290 9 23 5 9 [7, 17]) ++ search 179 [2015584, 4025594] 4 506 8 20 5 9 [6, 16]) ++ search 179 [2015584, 4025594] 4 722 7 15 5 9 [5, 15]) ++ search 179 [2015584, 4025594] 4 938 6 8 5 9 [4, 14]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4016]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4016_0, step_4016_1, step_4016_2, step_4016_3, step_4016_4, step_4016_5]

theorem empty_4016 : search 180 [2015584, 4025594] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_4016]
  rw [leaf_4017, leaf_4018, leaf_4019, leaf_4020, leaf_4021]
  rfl
