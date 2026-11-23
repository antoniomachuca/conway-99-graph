import Conway.Z11Kernel
import Conway.Z11Kernel.L742
import Conway.Z11Kernel.E743
import Conway.Z11Kernel.L746

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_741 : rowOpen [337734] 5 2019 5 11 [2] = true := by
  decide +kernel

theorem step_741_0 : step 0 [337734] 5 2019 5 11 5 [2] = some (6, 2019, 5, 11, 5, [2]) := by
  decide +kernel

theorem step_741_1 : step 1 [337734] 5 2019 5 11 5 [2] = some (6, 9795, 4, 10, 5, [1]) := by
  decide +kernel

theorem step_741_2 : step 2 [337734] 5 2019 5 11 5 [2] = some (6, 17571, 3, 7, 5, [0]) := by
  decide +kernel

theorem step_741_3 : step 3 [337734] 5 2019 5 11 5 [2] = none := by
  decide +kernel

theorem step_741_4 : step 4 [337734] 5 2019 5 11 5 [2] = none := by
  decide +kernel

theorem step_741_5 : step 5 [337734] 5 2019 5 11 5 [2] = none := by
  decide +kernel

theorem shape_741 : search 186 [337734] 5 2019 5 11 5 9 [2] =
    (((((search 185 [337734] 6 2019 5 11 5 9 [2] ++ search 185 [337734] 6 9795 4 10 5 9 [1]) ++ search 185 [337734] 6 17571 3 7 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_741]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_741_0, step_741_1, step_741_2, step_741_3, step_741_4, step_741_5]

theorem empty_741 : search 186 [337734] 5 2019 5 11 5 9 [2] = [] := by
  rw [shape_741]
  rw [leaf_742, empty_743, leaf_746]
  rfl
