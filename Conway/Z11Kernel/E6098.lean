import Conway.Z11Kernel
import Conway.Z11Kernel.L6099
import Conway.Z11Kernel.L6100
import Conway.Z11Kernel.E6101
import Conway.Z11Kernel.L6115
import Conway.Z11Kernel.L6116

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6098 : rowOpen [2015584, 2086994] 6 3026 8 22 [8, 10] = true := by
  decide +kernel

theorem step_6098_0 : step 0 [2015584, 2086994] 6 3026 8 22 5 [8, 10] = some (7, 3026, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_6098_1 : step 1 [2015584, 2086994] 6 3026 8 22 5 [8, 10] = some (7, 49682, 7, 21, 5, [7, 8]) := by
  decide +kernel

theorem step_6098_2 : step 2 [2015584, 2086994] 6 3026 8 22 5 [8, 10] = some (7, 96338, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_6098_3 : step 3 [2015584, 2086994] 6 3026 8 22 5 [8, 10] = some (7, 142994, 5, 13, 5, [5, 4]) := by
  decide +kernel

theorem step_6098_4 : step 4 [2015584, 2086994] 6 3026 8 22 5 [8, 10] = some (7, 189650, 4, 6, 5, [4, 2]) := by
  decide +kernel

theorem step_6098_5 : step 5 [2015584, 2086994] 6 3026 8 22 5 [8, 10] = none := by
  decide +kernel

theorem shape_6098 : search 177 [2015584, 2086994] 6 3026 8 22 5 9 [8, 10] =
    (((((search 176 [2015584, 2086994] 7 3026 8 22 5 9 [8, 10] ++ search 176 [2015584, 2086994] 7 49682 7 21 5 9 [7, 8]) ++ search 176 [2015584, 2086994] 7 96338 6 18 5 9 [6, 6]) ++ search 176 [2015584, 2086994] 7 142994 5 13 5 9 [5, 4]) ++ search 176 [2015584, 2086994] 7 189650 4 6 5 9 [4, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6098]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6098_0, step_6098_1, step_6098_2, step_6098_3, step_6098_4, step_6098_5]

theorem empty_6098 : search 177 [2015584, 2086994] 6 3026 8 22 5 9 [8, 10] = [] := by
  rw [shape_6098]
  rw [leaf_6099, leaf_6100, empty_6101, leaf_6115, leaf_6116]
  rfl
