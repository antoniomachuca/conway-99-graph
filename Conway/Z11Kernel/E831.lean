import Conway.Z11Kernel
import Conway.Z11Kernel.L832
import Conway.Z11Kernel.E833
import Conway.Z11Kernel.L838
import Conway.Z11Kernel.L839

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_831 : rowOpen [337734] 5 663 6 10 [4] = true := by
  decide +kernel

theorem step_831_0 : step 0 [337734] 5 663 6 10 5 [4] = some (6, 663, 6, 10, 5, [4]) := by
  decide +kernel

theorem step_831_1 : step 1 [337734] 5 663 6 10 5 [4] = some (6, 8439, 5, 9, 5, [3]) := by
  decide +kernel

theorem step_831_2 : step 2 [337734] 5 663 6 10 5 [4] = some (6, 16215, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_831_3 : step 3 [337734] 5 663 6 10 5 [4] = some (6, 23991, 3, 1, 5, [1]) := by
  decide +kernel

theorem step_831_4 : step 4 [337734] 5 663 6 10 5 [4] = none := by
  decide +kernel

theorem step_831_5 : step 5 [337734] 5 663 6 10 5 [4] = none := by
  decide +kernel

theorem shape_831 : search 186 [337734] 5 663 6 10 5 9 [4] =
    (((((search 185 [337734] 6 663 6 10 5 9 [4] ++ search 185 [337734] 6 8439 5 9 5 9 [3]) ++ search 185 [337734] 6 16215 4 6 5 9 [2]) ++ search 185 [337734] 6 23991 3 1 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_831]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_831_0, step_831_1, step_831_2, step_831_3, step_831_4, step_831_5]

theorem empty_831 : search 186 [337734] 5 663 6 10 5 9 [4] = [] := by
  rw [shape_831]
  rw [leaf_832, empty_833, leaf_838, leaf_839]
  rfl
