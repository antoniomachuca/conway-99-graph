import Conway.Z11Kernel
import Conway.Z11Kernel.L4955
import Conway.Z11Kernel.L4956
import Conway.Z11Kernel.E4957
import Conway.Z11Kernel.L4975
import Conway.Z11Kernel.L4976

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4954 : rowOpen [2015584, 3765314] 6 4322 7 17 [7, 11] = true := by
  decide +kernel

theorem step_4954_0 : step 0 [2015584, 3765314] 6 4322 7 17 5 [7, 11] = some (7, 4322, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_4954_1 : step 1 [2015584, 3765314] 6 4322 7 17 5 [7, 11] = some (7, 50978, 6, 16, 5, [6, 9]) := by
  decide +kernel

theorem step_4954_2 : step 2 [2015584, 3765314] 6 4322 7 17 5 [7, 11] = some (7, 97634, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_4954_3 : step 3 [2015584, 3765314] 6 4322 7 17 5 [7, 11] = some (7, 144290, 4, 8, 5, [4, 5]) := by
  decide +kernel

theorem step_4954_4 : step 4 [2015584, 3765314] 6 4322 7 17 5 [7, 11] = some (7, 190946, 3, 1, 5, [3, 3]) := by
  decide +kernel

theorem step_4954_5 : step 5 [2015584, 3765314] 6 4322 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_4954 : search 177 [2015584, 3765314] 6 4322 7 17 5 9 [7, 11] =
    (((((search 176 [2015584, 3765314] 7 4322 7 17 5 9 [7, 11] ++ search 176 [2015584, 3765314] 7 50978 6 16 5 9 [6, 9]) ++ search 176 [2015584, 3765314] 7 97634 5 13 5 9 [5, 7]) ++ search 176 [2015584, 3765314] 7 144290 4 8 5 9 [4, 5]) ++ search 176 [2015584, 3765314] 7 190946 3 1 5 9 [3, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4954]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4954_0, step_4954_1, step_4954_2, step_4954_3, step_4954_4, step_4954_5]

theorem empty_4954 : search 177 [2015584, 3765314] 6 4322 7 17 5 9 [7, 11] = [] := by
  rw [shape_4954]
  rw [leaf_4955, leaf_4956, empty_4957, leaf_4975, leaf_4976]
  rfl
