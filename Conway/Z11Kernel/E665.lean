import Conway.Z11Kernel
import Conway.Z11Kernel.L666
import Conway.Z11Kernel.L667
import Conway.Z11Kernel.L668
import Conway.Z11Kernel.L669

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_665 : rowOpen [337734] 6 12135 4 10 [3] = true := by
  decide +kernel

theorem step_665_0 : step 0 [337734] 6 12135 4 10 5 [3] = some (7, 12135, 4, 10, 5, [3]) := by
  decide +kernel

theorem step_665_1 : step 1 [337734] 6 12135 4 10 5 [3] = some (7, 58791, 3, 9, 5, [2]) := by
  decide +kernel

theorem step_665_2 : step 2 [337734] 6 12135 4 10 5 [3] = some (7, 105447, 2, 6, 5, [1]) := by
  decide +kernel

theorem step_665_3 : step 3 [337734] 6 12135 4 10 5 [3] = some (7, 152103, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_665_4 : step 4 [337734] 6 12135 4 10 5 [3] = none := by
  decide +kernel

theorem step_665_5 : step 5 [337734] 6 12135 4 10 5 [3] = none := by
  decide +kernel

theorem shape_665 : search 185 [337734] 6 12135 4 10 5 9 [3] =
    (((((search 184 [337734] 7 12135 4 10 5 9 [3] ++ search 184 [337734] 7 58791 3 9 5 9 [2]) ++ search 184 [337734] 7 105447 2 6 5 9 [1]) ++ search 184 [337734] 7 152103 1 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_665]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_665_0, step_665_1, step_665_2, step_665_3, step_665_4, step_665_5]

theorem empty_665 : search 185 [337734] 6 12135 4 10 5 9 [3] = [] := by
  rw [shape_665]
  rw [leaf_666, leaf_667, leaf_668, leaf_669]
  rfl
