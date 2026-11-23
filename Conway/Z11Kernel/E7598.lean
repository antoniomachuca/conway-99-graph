import Conway.Z11Kernel
import Conway.Z11Kernel.L7599
import Conway.Z11Kernel.L7600
import Conway.Z11Kernel.L7601
import Conway.Z11Kernel.L7602
import Conway.Z11Kernel.E7603
import Conway.Z11Kernel.L7623

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7598 : rowOpen [2015584, 4295594] 5 2810 9 25 [9, 11] = true := by
  decide +kernel

theorem step_7598_0 : step 0 [2015584, 4295594] 5 2810 9 25 5 [9, 11] = some (6, 2810, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_7598_1 : step 1 [2015584, 4295594] 5 2810 9 25 5 [9, 11] = some (6, 10586, 8, 24, 5, [8, 11]) := by
  decide +kernel

theorem step_7598_2 : step 2 [2015584, 4295594] 5 2810 9 25 5 [9, 11] = some (6, 18362, 7, 21, 5, [7, 11]) := by
  decide +kernel

theorem step_7598_3 : step 3 [2015584, 4295594] 5 2810 9 25 5 [9, 11] = some (6, 26138, 6, 16, 5, [6, 11]) := by
  decide +kernel

theorem step_7598_4 : step 4 [2015584, 4295594] 5 2810 9 25 5 [9, 11] = some (6, 33914, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_7598_5 : step 5 [2015584, 4295594] 5 2810 9 25 5 [9, 11] = some (6, 41690, 4, 0, 5, [4, 11]) := by
  decide +kernel

theorem shape_7598 : search 178 [2015584, 4295594] 5 2810 9 25 5 9 [9, 11] =
    (((((search 177 [2015584, 4295594] 6 2810 9 25 5 9 [9, 11] ++ search 177 [2015584, 4295594] 6 10586 8 24 5 9 [8, 11]) ++ search 177 [2015584, 4295594] 6 18362 7 21 5 9 [7, 11]) ++ search 177 [2015584, 4295594] 6 26138 6 16 5 9 [6, 11]) ++ search 177 [2015584, 4295594] 6 33914 5 9 5 9 [5, 11]) ++ search 177 [2015584, 4295594] 6 41690 4 0 5 9 [4, 11]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7598]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7598_0, step_7598_1, step_7598_2, step_7598_3, step_7598_4, step_7598_5]

theorem empty_7598 : search 178 [2015584, 4295594] 5 2810 9 25 5 9 [9, 11] = [] := by
  rw [shape_7598]
  rw [leaf_7599, leaf_7600, leaf_7601, leaf_7602, empty_7603, leaf_7623]
  rfl
