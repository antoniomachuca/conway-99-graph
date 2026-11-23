import Conway.Z11Kernel
import Conway.Z11Kernel.L968
import Conway.Z11Kernel.L969
import Conway.Z11Kernel.L970

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_967 : rowOpen [337734] 6 1599 5 13 [2] = true := by
  decide +kernel

theorem step_967_0 : step 0 [337734] 6 1599 5 13 5 [2] = some (7, 1599, 5, 13, 5, [2]) := by
  decide +kernel

theorem step_967_1 : step 1 [337734] 6 1599 5 13 5 [2] = some (7, 48255, 4, 12, 5, [1]) := by
  decide +kernel

theorem step_967_2 : step 2 [337734] 6 1599 5 13 5 [2] = some (7, 94911, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_967_3 : step 3 [337734] 6 1599 5 13 5 [2] = none := by
  decide +kernel

theorem step_967_4 : step 4 [337734] 6 1599 5 13 5 [2] = none := by
  decide +kernel

theorem step_967_5 : step 5 [337734] 6 1599 5 13 5 [2] = none := by
  decide +kernel

theorem shape_967 : search 185 [337734] 6 1599 5 13 5 9 [2] =
    (((((search 184 [337734] 7 1599 5 13 5 9 [2] ++ search 184 [337734] 7 48255 4 12 5 9 [1]) ++ search 184 [337734] 7 94911 3 9 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_967]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_967_0, step_967_1, step_967_2, step_967_3, step_967_4, step_967_5]

theorem empty_967 : search 185 [337734] 6 1599 5 13 5 9 [2] = [] := by
  rw [shape_967]
  rw [leaf_968, leaf_969, leaf_970]
  rfl
