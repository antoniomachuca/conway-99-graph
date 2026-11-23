import Conway.Z11Kernel
import Conway.Z11Kernel.E935

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_934 : rowOpen [337734] 7 17331 3 9 [0] = true := by
  decide +kernel

theorem step_934_0 : step 0 [337734] 7 17331 3 9 5 [0] = some (8, 17331, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_934_1 : step 1 [337734] 7 17331 3 9 5 [0] = none := by
  decide +kernel

theorem step_934_2 : step 2 [337734] 7 17331 3 9 5 [0] = none := by
  decide +kernel

theorem step_934_3 : step 3 [337734] 7 17331 3 9 5 [0] = none := by
  decide +kernel

theorem step_934_4 : step 4 [337734] 7 17331 3 9 5 [0] = none := by
  decide +kernel

theorem step_934_5 : step 5 [337734] 7 17331 3 9 5 [0] = none := by
  decide +kernel

theorem shape_934 : search 184 [337734] 7 17331 3 9 5 9 [0] =
    (((((search 183 [337734] 8 17331 3 9 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_934]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_934_0, step_934_1, step_934_2, step_934_3, step_934_4, step_934_5]

theorem empty_934 : search 184 [337734] 7 17331 3 9 5 9 [0] = [] := by
  rw [shape_934]
  rw [empty_935]
  rfl
