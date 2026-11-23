import Conway.Z11Kernel
import Conway.Z11Kernel.L656
import Conway.Z11Kernel.L657
import Conway.Z11Kernel.L658
import Conway.Z11Kernel.E659
import Conway.Z11Kernel.L674

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_655 : rowOpen [337734] 4 471 8 20 [10] = true := by
  decide +kernel

theorem step_655_0 : step 0 [337734] 4 471 8 20 5 [10] = some (5, 471, 8, 20, 5, [10]) := by
  decide +kernel

theorem step_655_1 : step 1 [337734] 4 471 8 20 5 [10] = some (5, 1767, 7, 19, 5, [8]) := by
  decide +kernel

theorem step_655_2 : step 2 [337734] 4 471 8 20 5 [10] = some (5, 3063, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_655_3 : step 3 [337734] 4 471 8 20 5 [10] = some (5, 4359, 5, 11, 5, [4]) := by
  decide +kernel

theorem step_655_4 : step 4 [337734] 4 471 8 20 5 [10] = some (5, 5655, 4, 4, 5, [2]) := by
  decide +kernel

theorem step_655_5 : step 5 [337734] 4 471 8 20 5 [10] = none := by
  decide +kernel

theorem shape_655 : search 187 [337734] 4 471 8 20 5 9 [10] =
    (((((search 186 [337734] 5 471 8 20 5 9 [10] ++ search 186 [337734] 5 1767 7 19 5 9 [8]) ++ search 186 [337734] 5 3063 6 16 5 9 [6]) ++ search 186 [337734] 5 4359 5 11 5 9 [4]) ++ search 186 [337734] 5 5655 4 4 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_655]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_655_0, step_655_1, step_655_2, step_655_3, step_655_4, step_655_5]

theorem empty_655 : search 187 [337734] 4 471 8 20 5 9 [10] = [] := by
  rw [shape_655]
  rw [leaf_656, leaf_657, leaf_658, empty_659, leaf_674]
  rfl
