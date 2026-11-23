import Conway.Z11Kernel
import Conway.Z11Kernel.L4904
import Conway.Z11Kernel.L4905
import Conway.Z11Kernel.L4906
import Conway.Z11Kernel.E4907
import Conway.Z11Kernel.L4924

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4903 : rowOpen [2015584, 3998594] 6 4322 7 17 [7, 11] = true := by
  decide +kernel

theorem step_4903_0 : step 0 [2015584, 3998594] 6 4322 7 17 5 [7, 11] = some (7, 4322, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_4903_1 : step 1 [2015584, 3998594] 6 4322 7 17 5 [7, 11] = some (7, 50978, 6, 16, 5, [6, 10]) := by
  decide +kernel

theorem step_4903_2 : step 2 [2015584, 3998594] 6 4322 7 17 5 [7, 11] = some (7, 97634, 5, 13, 5, [5, 9]) := by
  decide +kernel

theorem step_4903_3 : step 3 [2015584, 3998594] 6 4322 7 17 5 [7, 11] = some (7, 144290, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_4903_4 : step 4 [2015584, 3998594] 6 4322 7 17 5 [7, 11] = some (7, 190946, 3, 1, 5, [3, 7]) := by
  decide +kernel

theorem step_4903_5 : step 5 [2015584, 3998594] 6 4322 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_4903 : search 177 [2015584, 3998594] 6 4322 7 17 5 9 [7, 11] =
    (((((search 176 [2015584, 3998594] 7 4322 7 17 5 9 [7, 11] ++ search 176 [2015584, 3998594] 7 50978 6 16 5 9 [6, 10]) ++ search 176 [2015584, 3998594] 7 97634 5 13 5 9 [5, 9]) ++ search 176 [2015584, 3998594] 7 144290 4 8 5 9 [4, 8]) ++ search 176 [2015584, 3998594] 7 190946 3 1 5 9 [3, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4903]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4903_0, step_4903_1, step_4903_2, step_4903_3, step_4903_4, step_4903_5]

theorem empty_4903 : search 177 [2015584, 3998594] 6 4322 7 17 5 9 [7, 11] = [] := by
  rw [shape_4903]
  rw [leaf_4904, leaf_4905, leaf_4906, empty_4907, leaf_4924]
  rfl
