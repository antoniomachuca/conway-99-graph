import Conway.Z11Kernel
import Conway.Z11Kernel.L786
import Conway.Z11Kernel.E787
import Conway.Z11Kernel.E792
import Conway.Z11Kernel.E797

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_785 : rowOpen [337734] 5 2823 6 14 [6] = true := by
  decide +kernel

theorem step_785_0 : step 0 [337734] 5 2823 6 14 5 [6] = some (6, 2823, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_785_1 : step 1 [337734] 5 2823 6 14 5 [6] = some (6, 10599, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_785_2 : step 2 [337734] 5 2823 6 14 5 [6] = some (6, 18375, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_785_3 : step 3 [337734] 5 2823 6 14 5 [6] = some (6, 26151, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_785_4 : step 4 [337734] 5 2823 6 14 5 [6] = none := by
  decide +kernel

theorem step_785_5 : step 5 [337734] 5 2823 6 14 5 [6] = none := by
  decide +kernel

theorem shape_785 : search 186 [337734] 5 2823 6 14 5 9 [6] =
    (((((search 185 [337734] 6 2823 6 14 5 9 [6] ++ search 185 [337734] 6 10599 5 13 5 9 [5]) ++ search 185 [337734] 6 18375 4 10 5 9 [4]) ++ search 185 [337734] 6 26151 3 5 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_785]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_785_0, step_785_1, step_785_2, step_785_3, step_785_4, step_785_5]

theorem empty_785 : search 186 [337734] 5 2823 6 14 5 9 [6] = [] := by
  rw [shape_785]
  rw [leaf_786, empty_787, empty_792, empty_797]
  rfl
