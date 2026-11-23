import Conway.Z11Kernel
import Conway.Z11Kernel.E733
import Conway.Z11Kernel.E741
import Conway.Z11Kernel.L747

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_732 : rowOpen [337734] 4 723 6 12 [4] = true := by
  decide +kernel

theorem step_732_0 : step 0 [337734] 4 723 6 12 5 [4] = some (5, 723, 6, 12, 5, [4]) := by
  decide +kernel

theorem step_732_1 : step 1 [337734] 4 723 6 12 5 [4] = some (5, 2019, 5, 11, 5, [2]) := by
  decide +kernel

theorem step_732_2 : step 2 [337734] 4 723 6 12 5 [4] = some (5, 3315, 4, 8, 5, [0]) := by
  decide +kernel

theorem step_732_3 : step 3 [337734] 4 723 6 12 5 [4] = none := by
  decide +kernel

theorem step_732_4 : step 4 [337734] 4 723 6 12 5 [4] = none := by
  decide +kernel

theorem step_732_5 : step 5 [337734] 4 723 6 12 5 [4] = none := by
  decide +kernel

theorem shape_732 : search 187 [337734] 4 723 6 12 5 9 [4] =
    (((((search 186 [337734] 5 723 6 12 5 9 [4] ++ search 186 [337734] 5 2019 5 11 5 9 [2]) ++ search 186 [337734] 5 3315 4 8 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_732]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_732_0, step_732_1, step_732_2, step_732_3, step_732_4, step_732_5]

theorem empty_732 : search 187 [337734] 4 723 6 12 5 9 [4] = [] := by
  rw [shape_732]
  rw [empty_733, empty_741, leaf_747]
  rfl
