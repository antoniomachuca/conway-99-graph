import Conway.Z11Kernel
import Conway.Z11Kernel.E908
import Conway.Z11Kernel.L932
import Conway.Z11Kernel.E933

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_907 : rowOpen [337734] 5 1779 5 13 [2] = true := by
  decide +kernel

theorem step_907_0 : step 0 [337734] 5 1779 5 13 5 [2] = some (6, 1779, 5, 13, 5, [2]) := by
  decide +kernel

theorem step_907_1 : step 1 [337734] 5 1779 5 13 5 [2] = some (6, 9555, 4, 12, 5, [1]) := by
  decide +kernel

theorem step_907_2 : step 2 [337734] 5 1779 5 13 5 [2] = some (6, 17331, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_907_3 : step 3 [337734] 5 1779 5 13 5 [2] = none := by
  decide +kernel

theorem step_907_4 : step 4 [337734] 5 1779 5 13 5 [2] = none := by
  decide +kernel

theorem step_907_5 : step 5 [337734] 5 1779 5 13 5 [2] = none := by
  decide +kernel

theorem shape_907 : search 186 [337734] 5 1779 5 13 5 9 [2] =
    (((((search 185 [337734] 6 1779 5 13 5 9 [2] ++ search 185 [337734] 6 9555 4 12 5 9 [1]) ++ search 185 [337734] 6 17331 3 9 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_907]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_907_0, step_907_1, step_907_2, step_907_3, step_907_4, step_907_5]

theorem empty_907 : search 186 [337734] 5 1779 5 13 5 9 [2] = [] := by
  rw [shape_907]
  rw [empty_908, leaf_932, empty_933]
  rfl
