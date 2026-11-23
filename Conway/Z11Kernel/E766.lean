import Conway.Z11Kernel
import Conway.Z11Kernel.L767
import Conway.Z11Kernel.L768
import Conway.Z11Kernel.E769
import Conway.Z11Kernel.L773

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_766 : rowOpen [337734] 5 543 6 12 [4] = true := by
  decide +kernel

theorem step_766_0 : step 0 [337734] 5 543 6 12 5 [4] = some (6, 543, 6, 12, 5, [4]) := by
  decide +kernel

theorem step_766_1 : step 1 [337734] 5 543 6 12 5 [4] = some (6, 8319, 5, 11, 5, [3]) := by
  decide +kernel

theorem step_766_2 : step 2 [337734] 5 543 6 12 5 [4] = some (6, 16095, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_766_3 : step 3 [337734] 5 543 6 12 5 [4] = some (6, 23871, 3, 3, 5, [1]) := by
  decide +kernel

theorem step_766_4 : step 4 [337734] 5 543 6 12 5 [4] = none := by
  decide +kernel

theorem step_766_5 : step 5 [337734] 5 543 6 12 5 [4] = none := by
  decide +kernel

theorem shape_766 : search 186 [337734] 5 543 6 12 5 9 [4] =
    (((((search 185 [337734] 6 543 6 12 5 9 [4] ++ search 185 [337734] 6 8319 5 11 5 9 [3]) ++ search 185 [337734] 6 16095 4 8 5 9 [2]) ++ search 185 [337734] 6 23871 3 3 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_766]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_766_0, step_766_1, step_766_2, step_766_3, step_766_4, step_766_5]

theorem empty_766 : search 186 [337734] 5 543 6 12 5 9 [4] = [] := by
  rw [shape_766]
  rw [leaf_767, leaf_768, empty_769, leaf_773]
  rfl
