import Conway.Z11Kernel
import Conway.Z11Kernel.L704
import Conway.Z11Kernel.L705
import Conway.Z11Kernel.L706
import Conway.Z11Kernel.L707

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_703 : rowOpen [337734] 6 4179 5 11 [4] = true := by
  decide +kernel

theorem step_703_0 : step 0 [337734] 6 4179 5 11 5 [4] = some (7, 4179, 5, 11, 5, [4]) := by
  decide +kernel

theorem step_703_1 : step 1 [337734] 6 4179 5 11 5 [4] = some (7, 50835, 4, 10, 5, [3]) := by
  decide +kernel

theorem step_703_2 : step 2 [337734] 6 4179 5 11 5 [4] = some (7, 97491, 3, 7, 5, [2]) := by
  decide +kernel

theorem step_703_3 : step 3 [337734] 6 4179 5 11 5 [4] = some (7, 144147, 2, 2, 5, [1]) := by
  decide +kernel

theorem step_703_4 : step 4 [337734] 6 4179 5 11 5 [4] = none := by
  decide +kernel

theorem step_703_5 : step 5 [337734] 6 4179 5 11 5 [4] = none := by
  decide +kernel

theorem shape_703 : search 185 [337734] 6 4179 5 11 5 9 [4] =
    (((((search 184 [337734] 7 4179 5 11 5 9 [4] ++ search 184 [337734] 7 50835 4 10 5 9 [3]) ++ search 184 [337734] 7 97491 3 7 5 9 [2]) ++ search 184 [337734] 7 144147 2 2 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_703]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_703_0, step_703_1, step_703_2, step_703_3, step_703_4, step_703_5]

theorem empty_703 : search 185 [337734] 6 4179 5 11 5 9 [4] = [] := by
  rw [shape_703]
  rw [leaf_704, leaf_705, leaf_706, leaf_707]
  rfl
