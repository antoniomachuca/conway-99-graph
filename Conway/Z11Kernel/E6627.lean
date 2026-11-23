import Conway.Z11Kernel
import Conway.Z11Kernel.L6628
import Conway.Z11Kernel.L6629
import Conway.Z11Kernel.L6630
import Conway.Z11Kernel.L6631
import Conway.Z11Kernel.L6632
import Conway.Z11Kernel.L6633

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6627 : rowOpen [2015584, 3480194, 4581794] 4 85 9 25 [9, 18, 18] = true := by
  decide +kernel

theorem step_6627_0 : step 0 [2015584, 3480194, 4581794] 4 85 9 25 5 [9, 18, 18] = some (5, 85, 9, 25, 5, [9, 18, 18]) := by
  decide +kernel

theorem step_6627_1 : step 1 [2015584, 3480194, 4581794] 4 85 9 25 5 [9, 18, 18] = some (5, 1381, 8, 24, 5, [8, 15, 17]) := by
  decide +kernel

theorem step_6627_2 : step 2 [2015584, 3480194, 4581794] 4 85 9 25 5 [9, 18, 18] = some (5, 2677, 7, 21, 5, [7, 12, 16]) := by
  decide +kernel

theorem step_6627_3 : step 3 [2015584, 3480194, 4581794] 4 85 9 25 5 [9, 18, 18] = some (5, 3973, 6, 16, 5, [6, 9, 15]) := by
  decide +kernel

theorem step_6627_4 : step 4 [2015584, 3480194, 4581794] 4 85 9 25 5 [9, 18, 18] = some (5, 5269, 5, 9, 5, [5, 6, 14]) := by
  decide +kernel

theorem step_6627_5 : step 5 [2015584, 3480194, 4581794] 4 85 9 25 5 [9, 18, 18] = some (5, 6565, 4, 0, 5, [4, 3, 13]) := by
  decide +kernel

theorem shape_6627 : search 172 [2015584, 3480194, 4581794] 4 85 9 25 5 9 [9, 18, 18] =
    (((((search 171 [2015584, 3480194, 4581794] 5 85 9 25 5 9 [9, 18, 18] ++ search 171 [2015584, 3480194, 4581794] 5 1381 8 24 5 9 [8, 15, 17]) ++ search 171 [2015584, 3480194, 4581794] 5 2677 7 21 5 9 [7, 12, 16]) ++ search 171 [2015584, 3480194, 4581794] 5 3973 6 16 5 9 [6, 9, 15]) ++ search 171 [2015584, 3480194, 4581794] 5 5269 5 9 5 9 [5, 6, 14]) ++ search 171 [2015584, 3480194, 4581794] 5 6565 4 0 5 9 [4, 3, 13]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6627]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6627_0, step_6627_1, step_6627_2, step_6627_3, step_6627_4, step_6627_5]

theorem empty_6627 : search 172 [2015584, 3480194, 4581794] 4 85 9 25 5 9 [9, 18, 18] = [] := by
  rw [shape_6627]
  rw [leaf_6628, leaf_6629, leaf_6630, leaf_6631, leaf_6632, leaf_6633]
  rfl
