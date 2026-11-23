import Conway.Z11Kernel
import Conway.Z11Kernel.E909
import Conway.Z11Kernel.L921
import Conway.Z11Kernel.E922

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_908 : rowOpen [337734] 6 1779 5 13 [2] = true := by
  decide +kernel

theorem step_908_0 : step 0 [337734] 6 1779 5 13 5 [2] = some (7, 1779, 5, 13, 5, [2]) := by
  decide +kernel

theorem step_908_1 : step 1 [337734] 6 1779 5 13 5 [2] = some (7, 48435, 4, 12, 5, [1]) := by
  decide +kernel

theorem step_908_2 : step 2 [337734] 6 1779 5 13 5 [2] = some (7, 95091, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_908_3 : step 3 [337734] 6 1779 5 13 5 [2] = none := by
  decide +kernel

theorem step_908_4 : step 4 [337734] 6 1779 5 13 5 [2] = none := by
  decide +kernel

theorem step_908_5 : step 5 [337734] 6 1779 5 13 5 [2] = none := by
  decide +kernel

theorem shape_908 : search 185 [337734] 6 1779 5 13 5 9 [2] =
    (((((search 184 [337734] 7 1779 5 13 5 9 [2] ++ search 184 [337734] 7 48435 4 12 5 9 [1]) ++ search 184 [337734] 7 95091 3 9 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_908]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_908_0, step_908_1, step_908_2, step_908_3, step_908_4, step_908_5]

theorem empty_908 : search 185 [337734] 6 1779 5 13 5 9 [2] = [] := by
  rw [shape_908]
  rw [empty_909, leaf_921, empty_922]
  rfl
