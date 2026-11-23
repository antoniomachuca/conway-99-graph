import Conway.Z11Kernel
import Conway.Z11Kernel.L7208
import Conway.Z11Kernel.L7209
import Conway.Z11Kernel.L7210
import Conway.Z11Kernel.E7211

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7207 : rowOpen [2015584, 5935034] 6 27434 5 11 [5, 9] = true := by
  decide +kernel

theorem step_7207_0 : step 0 [2015584, 5935034] 6 27434 5 11 5 [5, 9] = some (7, 27434, 5, 11, 5, [5, 9]) := by
  decide +kernel

theorem step_7207_1 : step 1 [2015584, 5935034] 6 27434 5 11 5 [5, 9] = some (7, 74090, 4, 10, 5, [4, 8]) := by
  decide +kernel

theorem step_7207_2 : step 2 [2015584, 5935034] 6 27434 5 11 5 [5, 9] = some (7, 120746, 3, 7, 5, [3, 7]) := by
  decide +kernel

theorem step_7207_3 : step 3 [2015584, 5935034] 6 27434 5 11 5 [5, 9] = some (7, 167402, 2, 2, 5, [2, 6]) := by
  decide +kernel

theorem step_7207_4 : step 4 [2015584, 5935034] 6 27434 5 11 5 [5, 9] = none := by
  decide +kernel

theorem step_7207_5 : step 5 [2015584, 5935034] 6 27434 5 11 5 [5, 9] = none := by
  decide +kernel

theorem shape_7207 : search 177 [2015584, 5935034] 6 27434 5 11 5 9 [5, 9] =
    (((((search 176 [2015584, 5935034] 7 27434 5 11 5 9 [5, 9] ++ search 176 [2015584, 5935034] 7 74090 4 10 5 9 [4, 8]) ++ search 176 [2015584, 5935034] 7 120746 3 7 5 9 [3, 7]) ++ search 176 [2015584, 5935034] 7 167402 2 2 5 9 [2, 6]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7207]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7207_0, step_7207_1, step_7207_2, step_7207_3, step_7207_4, step_7207_5]

theorem empty_7207 : search 177 [2015584, 5935034] 6 27434 5 11 5 9 [5, 9] = [] := by
  rw [shape_7207]
  rw [leaf_7208, leaf_7209, leaf_7210, empty_7211]
  rfl
