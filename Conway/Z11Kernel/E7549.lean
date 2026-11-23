import Conway.Z11Kernel
import Conway.Z11Kernel.L7550
import Conway.Z11Kernel.L7551
import Conway.Z11Kernel.L7552
import Conway.Z11Kernel.L7553
import Conway.Z11Kernel.E7554
import Conway.Z11Kernel.L7573

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7549 : rowOpen [2015584, 5695274] 5 2810 9 25 [9, 11] = true := by
  decide +kernel

theorem step_7549_0 : step 0 [2015584, 5695274] 5 2810 9 25 5 [9, 11] = some (6, 2810, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_7549_1 : step 1 [2015584, 5695274] 5 2810 9 25 5 [9, 11] = some (6, 10586, 8, 24, 5, [8, 11]) := by
  decide +kernel

theorem step_7549_2 : step 2 [2015584, 5695274] 5 2810 9 25 5 [9, 11] = some (6, 18362, 7, 21, 5, [7, 11]) := by
  decide +kernel

theorem step_7549_3 : step 3 [2015584, 5695274] 5 2810 9 25 5 [9, 11] = some (6, 26138, 6, 16, 5, [6, 11]) := by
  decide +kernel

theorem step_7549_4 : step 4 [2015584, 5695274] 5 2810 9 25 5 [9, 11] = some (6, 33914, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_7549_5 : step 5 [2015584, 5695274] 5 2810 9 25 5 [9, 11] = some (6, 41690, 4, 0, 5, [4, 11]) := by
  decide +kernel

theorem shape_7549 : search 178 [2015584, 5695274] 5 2810 9 25 5 9 [9, 11] =
    (((((search 177 [2015584, 5695274] 6 2810 9 25 5 9 [9, 11] ++ search 177 [2015584, 5695274] 6 10586 8 24 5 9 [8, 11]) ++ search 177 [2015584, 5695274] 6 18362 7 21 5 9 [7, 11]) ++ search 177 [2015584, 5695274] 6 26138 6 16 5 9 [6, 11]) ++ search 177 [2015584, 5695274] 6 33914 5 9 5 9 [5, 11]) ++ search 177 [2015584, 5695274] 6 41690 4 0 5 9 [4, 11]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7549]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7549_0, step_7549_1, step_7549_2, step_7549_3, step_7549_4, step_7549_5]

theorem empty_7549 : search 178 [2015584, 5695274] 5 2810 9 25 5 9 [9, 11] = [] := by
  rw [shape_7549]
  rw [leaf_7550, leaf_7551, leaf_7552, leaf_7553, empty_7554, leaf_7573]
  rfl
