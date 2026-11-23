import Conway.Z11Kernel
import Conway.Z11Kernel.L744
import Conway.Z11Kernel.L745

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_743 : rowOpen [337734] 6 9795 4 10 [1] = true := by
  decide +kernel

theorem step_743_0 : step 0 [337734] 6 9795 4 10 5 [1] = some (7, 9795, 4, 10, 5, [1]) := by
  decide +kernel

theorem step_743_1 : step 1 [337734] 6 9795 4 10 5 [1] = some (7, 56451, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_743_2 : step 2 [337734] 6 9795 4 10 5 [1] = none := by
  decide +kernel

theorem step_743_3 : step 3 [337734] 6 9795 4 10 5 [1] = none := by
  decide +kernel

theorem step_743_4 : step 4 [337734] 6 9795 4 10 5 [1] = none := by
  decide +kernel

theorem step_743_5 : step 5 [337734] 6 9795 4 10 5 [1] = none := by
  decide +kernel

theorem shape_743 : search 185 [337734] 6 9795 4 10 5 9 [1] =
    (((((search 184 [337734] 7 9795 4 10 5 9 [1] ++ search 184 [337734] 7 56451 3 9 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_743]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_743_0, step_743_1, step_743_2, step_743_3, step_743_4, step_743_5]

theorem empty_743 : search 185 [337734] 6 9795 4 10 5 9 [1] = [] := by
  rw [shape_743]
  rw [leaf_744, leaf_745]
  rfl
