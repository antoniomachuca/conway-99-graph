import Conway.Z11Kernel
import Conway.Z11Kernel.L7265
import Conway.Z11Kernel.E7266
import Conway.Z11Kernel.L7287
import Conway.Z11Kernel.L7288

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7264 : rowOpen [2015584, 5468474] 6 27434 5 11 [5, 9] = true := by
  decide +kernel

theorem step_7264_0 : step 0 [2015584, 5468474] 6 27434 5 11 5 [5, 9] = some (7, 27434, 5, 11, 5, [5, 9]) := by
  decide +kernel

theorem step_7264_1 : step 1 [2015584, 5468474] 6 27434 5 11 5 [5, 9] = some (7, 74090, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_7264_2 : step 2 [2015584, 5468474] 6 27434 5 11 5 [5, 9] = some (7, 120746, 3, 7, 5, [3, 3]) := by
  decide +kernel

theorem step_7264_3 : step 3 [2015584, 5468474] 6 27434 5 11 5 [5, 9] = some (7, 167402, 2, 2, 5, [2, 0]) := by
  decide +kernel

theorem step_7264_4 : step 4 [2015584, 5468474] 6 27434 5 11 5 [5, 9] = none := by
  decide +kernel

theorem step_7264_5 : step 5 [2015584, 5468474] 6 27434 5 11 5 [5, 9] = none := by
  decide +kernel

theorem shape_7264 : search 177 [2015584, 5468474] 6 27434 5 11 5 9 [5, 9] =
    (((((search 176 [2015584, 5468474] 7 27434 5 11 5 9 [5, 9] ++ search 176 [2015584, 5468474] 7 74090 4 10 5 9 [4, 6]) ++ search 176 [2015584, 5468474] 7 120746 3 7 5 9 [3, 3]) ++ search 176 [2015584, 5468474] 7 167402 2 2 5 9 [2, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7264]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7264_0, step_7264_1, step_7264_2, step_7264_3, step_7264_4, step_7264_5]

theorem empty_7264 : search 177 [2015584, 5468474] 6 27434 5 11 5 9 [5, 9] = [] := by
  rw [shape_7264]
  rw [leaf_7265, empty_7266, leaf_7287, leaf_7288]
  rfl
