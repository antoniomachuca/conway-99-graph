import Conway.Z11Kernel
import Conway.Z11Kernel.E947
import Conway.Z11Kernel.E960
import Conway.Z11Kernel.L974

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_946 : rowOpen [337734] 3 87 7 15 [7] = true := by
  decide +kernel

theorem step_946_0 : step 0 [337734] 3 87 7 15 5 [7] = some (4, 87, 7, 15, 5, [7]) := by
  decide +kernel

theorem step_946_1 : step 1 [337734] 3 87 7 15 5 [7] = some (4, 303, 6, 14, 5, [4]) := by
  decide +kernel

theorem step_946_2 : step 2 [337734] 3 87 7 15 5 [7] = some (4, 519, 5, 11, 5, [1]) := by
  decide +kernel

theorem step_946_3 : step 3 [337734] 3 87 7 15 5 [7] = none := by
  decide +kernel

theorem step_946_4 : step 4 [337734] 3 87 7 15 5 [7] = none := by
  decide +kernel

theorem step_946_5 : step 5 [337734] 3 87 7 15 5 [7] = none := by
  decide +kernel

theorem shape_946 : search 188 [337734] 3 87 7 15 5 9 [7] =
    (((((search 187 [337734] 4 87 7 15 5 9 [7] ++ search 187 [337734] 4 303 6 14 5 9 [4]) ++ search 187 [337734] 4 519 5 11 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_946]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_946_0, step_946_1, step_946_2, step_946_3, step_946_4, step_946_5]

theorem empty_946 : search 188 [337734] 3 87 7 15 5 9 [7] = [] := by
  rw [shape_946]
  rw [empty_947, empty_960, leaf_974]
  rfl
