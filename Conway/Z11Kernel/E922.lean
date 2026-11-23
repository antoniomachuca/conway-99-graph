import Conway.Z11Kernel
import Conway.Z11Kernel.E923

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_922 : rowOpen [337734] 7 95091 3 9 [0] = true := by
  decide +kernel

theorem step_922_0 : step 0 [337734] 7 95091 3 9 5 [0] = some (8, 95091, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_922_1 : step 1 [337734] 7 95091 3 9 5 [0] = none := by
  decide +kernel

theorem step_922_2 : step 2 [337734] 7 95091 3 9 5 [0] = none := by
  decide +kernel

theorem step_922_3 : step 3 [337734] 7 95091 3 9 5 [0] = none := by
  decide +kernel

theorem step_922_4 : step 4 [337734] 7 95091 3 9 5 [0] = none := by
  decide +kernel

theorem step_922_5 : step 5 [337734] 7 95091 3 9 5 [0] = none := by
  decide +kernel

theorem shape_922 : search 184 [337734] 7 95091 3 9 5 9 [0] =
    (((((search 183 [337734] 8 95091 3 9 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_922]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_922_0, step_922_1, step_922_2, step_922_3, step_922_4, step_922_5]

theorem empty_922 : search 184 [337734] 7 95091 3 9 5 9 [0] = [] := by
  rw [shape_922]
  rw [empty_923]
  rfl
