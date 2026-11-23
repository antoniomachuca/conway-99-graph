import Conway.Z11Kernel
import Conway.Z11Kernel.L7813
import Conway.Z11Kernel.L7814
import Conway.Z11Kernel.E7815
import Conway.Z11Kernel.L7836
import Conway.Z11Kernel.L7837
import Conway.Z11Kernel.L7838

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7812 : rowOpen [2015584, 5150954] 5 2810 9 25 [9, 11] = true := by
  decide +kernel

theorem step_7812_0 : step 0 [2015584, 5150954] 5 2810 9 25 5 [9, 11] = some (6, 2810, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_7812_1 : step 1 [2015584, 5150954] 5 2810 9 25 5 [9, 11] = some (6, 10586, 8, 24, 5, [8, 9]) := by
  decide +kernel

theorem step_7812_2 : step 2 [2015584, 5150954] 5 2810 9 25 5 [9, 11] = some (6, 18362, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_7812_3 : step 3 [2015584, 5150954] 5 2810 9 25 5 [9, 11] = some (6, 26138, 6, 16, 5, [6, 5]) := by
  decide +kernel

theorem step_7812_4 : step 4 [2015584, 5150954] 5 2810 9 25 5 [9, 11] = some (6, 33914, 5, 9, 5, [5, 3]) := by
  decide +kernel

theorem step_7812_5 : step 5 [2015584, 5150954] 5 2810 9 25 5 [9, 11] = some (6, 41690, 4, 0, 5, [4, 1]) := by
  decide +kernel

theorem shape_7812 : search 178 [2015584, 5150954] 5 2810 9 25 5 9 [9, 11] =
    (((((search 177 [2015584, 5150954] 6 2810 9 25 5 9 [9, 11] ++ search 177 [2015584, 5150954] 6 10586 8 24 5 9 [8, 9]) ++ search 177 [2015584, 5150954] 6 18362 7 21 5 9 [7, 7]) ++ search 177 [2015584, 5150954] 6 26138 6 16 5 9 [6, 5]) ++ search 177 [2015584, 5150954] 6 33914 5 9 5 9 [5, 3]) ++ search 177 [2015584, 5150954] 6 41690 4 0 5 9 [4, 1]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7812]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7812_0, step_7812_1, step_7812_2, step_7812_3, step_7812_4, step_7812_5]

theorem empty_7812 : search 178 [2015584, 5150954] 5 2810 9 25 5 9 [9, 11] = [] := by
  rw [shape_7812]
  rw [leaf_7813, leaf_7814, empty_7815, leaf_7836, leaf_7837, leaf_7838]
  rfl
