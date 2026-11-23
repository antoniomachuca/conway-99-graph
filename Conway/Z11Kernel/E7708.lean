import Conway.Z11Kernel
import Conway.Z11Kernel.L7709
import Conway.Z11Kernel.L7710
import Conway.Z11Kernel.E7711
import Conway.Z11Kernel.L7731
import Conway.Z11Kernel.L7732
import Conway.Z11Kernel.L7733

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7708 : rowOpen [2015584, 5617514] 5 2810 9 25 [9, 11] = true := by
  decide +kernel

theorem step_7708_0 : step 0 [2015584, 5617514] 5 2810 9 25 5 [9, 11] = some (6, 2810, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_7708_1 : step 1 [2015584, 5617514] 5 2810 9 25 5 [9, 11] = some (6, 10586, 8, 24, 5, [8, 9]) := by
  decide +kernel

theorem step_7708_2 : step 2 [2015584, 5617514] 5 2810 9 25 5 [9, 11] = some (6, 18362, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_7708_3 : step 3 [2015584, 5617514] 5 2810 9 25 5 [9, 11] = some (6, 26138, 6, 16, 5, [6, 5]) := by
  decide +kernel

theorem step_7708_4 : step 4 [2015584, 5617514] 5 2810 9 25 5 [9, 11] = some (6, 33914, 5, 9, 5, [5, 3]) := by
  decide +kernel

theorem step_7708_5 : step 5 [2015584, 5617514] 5 2810 9 25 5 [9, 11] = some (6, 41690, 4, 0, 5, [4, 1]) := by
  decide +kernel

theorem shape_7708 : search 178 [2015584, 5617514] 5 2810 9 25 5 9 [9, 11] =
    (((((search 177 [2015584, 5617514] 6 2810 9 25 5 9 [9, 11] ++ search 177 [2015584, 5617514] 6 10586 8 24 5 9 [8, 9]) ++ search 177 [2015584, 5617514] 6 18362 7 21 5 9 [7, 7]) ++ search 177 [2015584, 5617514] 6 26138 6 16 5 9 [6, 5]) ++ search 177 [2015584, 5617514] 6 33914 5 9 5 9 [5, 3]) ++ search 177 [2015584, 5617514] 6 41690 4 0 5 9 [4, 1]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7708]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7708_0, step_7708_1, step_7708_2, step_7708_3, step_7708_4, step_7708_5]

theorem empty_7708 : search 178 [2015584, 5617514] 5 2810 9 25 5 9 [9, 11] = [] := by
  rw [shape_7708]
  rw [leaf_7709, leaf_7710, empty_7711, leaf_7731, leaf_7732, leaf_7733]
  rfl
