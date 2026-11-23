import Conway.Z11Kernel
import Conway.Z11Kernel.E934

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_933 : rowOpen [337734] 6 17331 3 9 [0] = true := by
  decide +kernel

theorem step_933_0 : step 0 [337734] 6 17331 3 9 5 [0] = some (7, 17331, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_933_1 : step 1 [337734] 6 17331 3 9 5 [0] = none := by
  decide +kernel

theorem step_933_2 : step 2 [337734] 6 17331 3 9 5 [0] = none := by
  decide +kernel

theorem step_933_3 : step 3 [337734] 6 17331 3 9 5 [0] = none := by
  decide +kernel

theorem step_933_4 : step 4 [337734] 6 17331 3 9 5 [0] = none := by
  decide +kernel

theorem step_933_5 : step 5 [337734] 6 17331 3 9 5 [0] = none := by
  decide +kernel

theorem shape_933 : search 185 [337734] 6 17331 3 9 5 9 [0] =
    (((((search 184 [337734] 7 17331 3 9 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_933]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_933_0, step_933_1, step_933_2, step_933_3, step_933_4, step_933_5]

theorem empty_933 : search 185 [337734] 6 17331 3 9 5 9 [0] = [] := by
  rw [shape_933]
  rw [empty_934]
  rfl
