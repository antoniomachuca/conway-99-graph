import Conway.Z11Kernel
import Conway.Z11Kernel.L6102
import Conway.Z11Kernel.L6103
import Conway.Z11Kernel.L6104
import Conway.Z11Kernel.E6105
import Conway.Z11Kernel.L6114

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6101 : rowOpen [2015584, 2086994] 7 96338 6 18 [6, 6] = true := by
  decide +kernel

theorem step_6101_0 : step 0 [2015584, 2086994] 7 96338 6 18 5 [6, 6] = some (8, 96338, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_6101_1 : step 1 [2015584, 2086994] 7 96338 6 18 5 [6, 6] = some (8, 376274, 5, 17, 5, [5, 5]) := by
  decide +kernel

theorem step_6101_2 : step 2 [2015584, 2086994] 7 96338 6 18 5 [6, 6] = some (8, 656210, 4, 14, 5, [4, 4]) := by
  decide +kernel

theorem step_6101_3 : step 3 [2015584, 2086994] 7 96338 6 18 5 [6, 6] = some (8, 936146, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_6101_4 : step 4 [2015584, 2086994] 7 96338 6 18 5 [6, 6] = some (8, 1216082, 2, 2, 5, [2, 2]) := by
  decide +kernel

theorem step_6101_5 : step 5 [2015584, 2086994] 7 96338 6 18 5 [6, 6] = none := by
  decide +kernel

theorem shape_6101 : search 176 [2015584, 2086994] 7 96338 6 18 5 9 [6, 6] =
    (((((search 175 [2015584, 2086994] 8 96338 6 18 5 9 [6, 6] ++ search 175 [2015584, 2086994] 8 376274 5 17 5 9 [5, 5]) ++ search 175 [2015584, 2086994] 8 656210 4 14 5 9 [4, 4]) ++ search 175 [2015584, 2086994] 8 936146 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2086994] 8 1216082 2 2 5 9 [2, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6101]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6101_0, step_6101_1, step_6101_2, step_6101_3, step_6101_4, step_6101_5]

theorem empty_6101 : search 176 [2015584, 2086994] 7 96338 6 18 5 9 [6, 6] = [] := by
  rw [shape_6101]
  rw [leaf_6102, leaf_6103, leaf_6104, empty_6105, leaf_6114]
  rfl
