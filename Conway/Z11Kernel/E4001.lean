import Conway.Z11Kernel
import Conway.Z11Kernel.L4002
import Conway.Z11Kernel.L4003
import Conway.Z11Kernel.L4004
import Conway.Z11Kernel.L4005
import Conway.Z11Kernel.L4006

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4001 : rowOpen [2015584, 4025594, 4036394] 4 115 9 23 [9, 19, 17] = true := by
  decide +kernel

theorem step_4001_0 : step 0 [2015584, 4025594, 4036394] 4 115 9 23 5 [9, 19, 17] = some (5, 115, 9, 23, 5, [9, 19, 17]) := by
  decide +kernel

theorem step_4001_1 : step 1 [2015584, 4025594, 4036394] 4 115 9 23 5 [9, 19, 17] = some (5, 1411, 8, 22, 5, [8, 15, 17]) := by
  decide +kernel

theorem step_4001_2 : step 2 [2015584, 4025594, 4036394] 4 115 9 23 5 [9, 19, 17] = some (5, 2707, 7, 19, 5, [7, 11, 17]) := by
  decide +kernel

theorem step_4001_3 : step 3 [2015584, 4025594, 4036394] 4 115 9 23 5 [9, 19, 17] = some (5, 4003, 6, 14, 5, [6, 7, 17]) := by
  decide +kernel

theorem step_4001_4 : step 4 [2015584, 4025594, 4036394] 4 115 9 23 5 [9, 19, 17] = some (5, 5299, 5, 7, 5, [5, 3, 17]) := by
  decide +kernel

theorem step_4001_5 : step 5 [2015584, 4025594, 4036394] 4 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem shape_4001 : search 172 [2015584, 4025594, 4036394] 4 115 9 23 5 9 [9, 19, 17] =
    (((((search 171 [2015584, 4025594, 4036394] 5 115 9 23 5 9 [9, 19, 17] ++ search 171 [2015584, 4025594, 4036394] 5 1411 8 22 5 9 [8, 15, 17]) ++ search 171 [2015584, 4025594, 4036394] 5 2707 7 19 5 9 [7, 11, 17]) ++ search 171 [2015584, 4025594, 4036394] 5 4003 6 14 5 9 [6, 7, 17]) ++ search 171 [2015584, 4025594, 4036394] 5 5299 5 7 5 9 [5, 3, 17]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4001]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4001_0, step_4001_1, step_4001_2, step_4001_3, step_4001_4, step_4001_5]

theorem empty_4001 : search 172 [2015584, 4025594, 4036394] 4 115 9 23 5 9 [9, 19, 17] = [] := by
  rw [shape_4001]
  rw [leaf_4002, leaf_4003, leaf_4004, leaf_4005, leaf_4006]
  rfl
