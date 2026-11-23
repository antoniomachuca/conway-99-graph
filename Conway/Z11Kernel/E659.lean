import Conway.Z11Kernel
import Conway.Z11Kernel.E660
import Conway.Z11Kernel.E665
import Conway.Z11Kernel.L670
import Conway.Z11Kernel.E671

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_659 : rowOpen [337734] 5 4359 5 11 [4] = true := by
  decide +kernel

theorem step_659_0 : step 0 [337734] 5 4359 5 11 5 [4] = some (6, 4359, 5, 11, 5, [4]) := by
  decide +kernel

theorem step_659_1 : step 1 [337734] 5 4359 5 11 5 [4] = some (6, 12135, 4, 10, 5, [3]) := by
  decide +kernel

theorem step_659_2 : step 2 [337734] 5 4359 5 11 5 [4] = some (6, 19911, 3, 7, 5, [2]) := by
  decide +kernel

theorem step_659_3 : step 3 [337734] 5 4359 5 11 5 [4] = some (6, 27687, 2, 2, 5, [1]) := by
  decide +kernel

theorem step_659_4 : step 4 [337734] 5 4359 5 11 5 [4] = none := by
  decide +kernel

theorem step_659_5 : step 5 [337734] 5 4359 5 11 5 [4] = none := by
  decide +kernel

theorem shape_659 : search 186 [337734] 5 4359 5 11 5 9 [4] =
    (((((search 185 [337734] 6 4359 5 11 5 9 [4] ++ search 185 [337734] 6 12135 4 10 5 9 [3]) ++ search 185 [337734] 6 19911 3 7 5 9 [2]) ++ search 185 [337734] 6 27687 2 2 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_659]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_659_0, step_659_1, step_659_2, step_659_3, step_659_4, step_659_5]

theorem empty_659 : search 186 [337734] 5 4359 5 11 5 9 [4] = [] := by
  rw [shape_659]
  rw [empty_660, empty_665, leaf_670, empty_671]
  rfl
