import Conway.Z11Kernel
import Conway.Z11Kernel.L734
import Conway.Z11Kernel.L735
import Conway.Z11Kernel.E736
import Conway.Z11Kernel.L740

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_733 : rowOpen [337734] 5 723 6 12 [4] = true := by
  decide +kernel

theorem step_733_0 : step 0 [337734] 5 723 6 12 5 [4] = some (6, 723, 6, 12, 5, [4]) := by
  decide +kernel

theorem step_733_1 : step 1 [337734] 5 723 6 12 5 [4] = some (6, 8499, 5, 11, 5, [3]) := by
  decide +kernel

theorem step_733_2 : step 2 [337734] 5 723 6 12 5 [4] = some (6, 16275, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_733_3 : step 3 [337734] 5 723 6 12 5 [4] = some (6, 24051, 3, 3, 5, [1]) := by
  decide +kernel

theorem step_733_4 : step 4 [337734] 5 723 6 12 5 [4] = none := by
  decide +kernel

theorem step_733_5 : step 5 [337734] 5 723 6 12 5 [4] = none := by
  decide +kernel

theorem shape_733 : search 186 [337734] 5 723 6 12 5 9 [4] =
    (((((search 185 [337734] 6 723 6 12 5 9 [4] ++ search 185 [337734] 6 8499 5 11 5 9 [3]) ++ search 185 [337734] 6 16275 4 8 5 9 [2]) ++ search 185 [337734] 6 24051 3 3 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_733]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_733_0, step_733_1, step_733_2, step_733_3, step_733_4, step_733_5]

theorem empty_733 : search 186 [337734] 5 723 6 12 5 9 [4] = [] := by
  rw [shape_733]
  rw [leaf_734, leaf_735, empty_736, leaf_740]
  rfl
