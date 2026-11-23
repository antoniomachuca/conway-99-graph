import Conway.Z11Kernel
import Conway.Z11Kernel.L910
import Conway.Z11Kernel.L911
import Conway.Z11Kernel.E912

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_909 : rowOpen [337734] 7 1779 5 13 [2] = true := by
  decide +kernel

theorem step_909_0 : step 0 [337734] 7 1779 5 13 5 [2] = some (8, 1779, 5, 13, 5, [2]) := by
  decide +kernel

theorem step_909_1 : step 1 [337734] 7 1779 5 13 5 [2] = some (8, 281715, 4, 12, 5, [1]) := by
  decide +kernel

theorem step_909_2 : step 2 [337734] 7 1779 5 13 5 [2] = some (8, 561651, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_909_3 : step 3 [337734] 7 1779 5 13 5 [2] = none := by
  decide +kernel

theorem step_909_4 : step 4 [337734] 7 1779 5 13 5 [2] = none := by
  decide +kernel

theorem step_909_5 : step 5 [337734] 7 1779 5 13 5 [2] = none := by
  decide +kernel

theorem shape_909 : search 184 [337734] 7 1779 5 13 5 9 [2] =
    (((((search 183 [337734] 8 1779 5 13 5 9 [2] ++ search 183 [337734] 8 281715 4 12 5 9 [1]) ++ search 183 [337734] 8 561651 3 9 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_909]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_909_0, step_909_1, step_909_2, step_909_3, step_909_4, step_909_5]

theorem empty_909 : search 184 [337734] 7 1779 5 13 5 9 [2] = [] := by
  rw [shape_909]
  rw [leaf_910, leaf_911, empty_912]
  rfl
