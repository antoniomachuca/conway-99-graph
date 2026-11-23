import Conway.Z11Kernel
import Conway.Z11Kernel.L770
import Conway.Z11Kernel.L771
import Conway.Z11Kernel.L772

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_769 : rowOpen [337734] 6 16095 4 8 [2] = true := by
  decide +kernel

theorem step_769_0 : step 0 [337734] 6 16095 4 8 5 [2] = some (7, 16095, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_769_1 : step 1 [337734] 6 16095 4 8 5 [2] = some (7, 62751, 3, 7, 5, [1]) := by
  decide +kernel

theorem step_769_2 : step 2 [337734] 6 16095 4 8 5 [2] = some (7, 109407, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_769_3 : step 3 [337734] 6 16095 4 8 5 [2] = none := by
  decide +kernel

theorem step_769_4 : step 4 [337734] 6 16095 4 8 5 [2] = none := by
  decide +kernel

theorem step_769_5 : step 5 [337734] 6 16095 4 8 5 [2] = none := by
  decide +kernel

theorem shape_769 : search 185 [337734] 6 16095 4 8 5 9 [2] =
    (((((search 184 [337734] 7 16095 4 8 5 9 [2] ++ search 184 [337734] 7 62751 3 7 5 9 [1]) ++ search 184 [337734] 7 109407 2 4 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_769]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_769_0, step_769_1, step_769_2, step_769_3, step_769_4, step_769_5]

theorem empty_769 : search 185 [337734] 6 16095 4 8 5 9 [2] = [] := by
  rw [shape_769]
  rw [leaf_770, leaf_771, leaf_772]
  rfl
