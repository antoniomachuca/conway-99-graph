import Conway.Z11Kernel
import Conway.Z11Kernel.L783
import Conway.Z11Kernel.L784
import Conway.Z11Kernel.E785
import Conway.Z11Kernel.E801
import Conway.Z11Kernel.L809

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_782 : rowOpen [337734] 4 231 8 18 [10] = true := by
  decide +kernel

theorem step_782_0 : step 0 [337734] 4 231 8 18 5 [10] = some (5, 231, 8, 18, 5, [10]) := by
  decide +kernel

theorem step_782_1 : step 1 [337734] 4 231 8 18 5 [10] = some (5, 1527, 7, 17, 5, [8]) := by
  decide +kernel

theorem step_782_2 : step 2 [337734] 4 231 8 18 5 [10] = some (5, 2823, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_782_3 : step 3 [337734] 4 231 8 18 5 [10] = some (5, 4119, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_782_4 : step 4 [337734] 4 231 8 18 5 [10] = some (5, 5415, 4, 2, 5, [2]) := by
  decide +kernel

theorem step_782_5 : step 5 [337734] 4 231 8 18 5 [10] = none := by
  decide +kernel

theorem shape_782 : search 187 [337734] 4 231 8 18 5 9 [10] =
    (((((search 186 [337734] 5 231 8 18 5 9 [10] ++ search 186 [337734] 5 1527 7 17 5 9 [8]) ++ search 186 [337734] 5 2823 6 14 5 9 [6]) ++ search 186 [337734] 5 4119 5 9 5 9 [4]) ++ search 186 [337734] 5 5415 4 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_782]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_782_0, step_782_1, step_782_2, step_782_3, step_782_4, step_782_5]

theorem empty_782 : search 187 [337734] 4 231 8 18 5 9 [10] = [] := by
  rw [shape_782]
  rw [leaf_783, leaf_784, empty_785, empty_801, leaf_809]
  rfl
