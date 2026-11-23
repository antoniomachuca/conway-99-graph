import Conway.Z11Kernel
import Conway.Z11Kernel.L820
import Conway.Z11Kernel.L821
import Conway.Z11Kernel.L822
import Conway.Z11Kernel.L823

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_819 : rowOpen [337734] 6 17295 4 10 [3] = true := by
  decide +kernel

theorem step_819_0 : step 0 [337734] 6 17295 4 10 5 [3] = some (7, 17295, 4, 10, 5, [3]) := by
  decide +kernel

theorem step_819_1 : step 1 [337734] 6 17295 4 10 5 [3] = some (7, 63951, 3, 9, 5, [2]) := by
  decide +kernel

theorem step_819_2 : step 2 [337734] 6 17295 4 10 5 [3] = some (7, 110607, 2, 6, 5, [1]) := by
  decide +kernel

theorem step_819_3 : step 3 [337734] 6 17295 4 10 5 [3] = some (7, 157263, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_819_4 : step 4 [337734] 6 17295 4 10 5 [3] = none := by
  decide +kernel

theorem step_819_5 : step 5 [337734] 6 17295 4 10 5 [3] = none := by
  decide +kernel

theorem shape_819 : search 185 [337734] 6 17295 4 10 5 9 [3] =
    (((((search 184 [337734] 7 17295 4 10 5 9 [3] ++ search 184 [337734] 7 63951 3 9 5 9 [2]) ++ search 184 [337734] 7 110607 2 6 5 9 [1]) ++ search 184 [337734] 7 157263 1 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_819]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_819_0, step_819_1, step_819_2, step_819_3, step_819_4, step_819_5]

theorem empty_819 : search 185 [337734] 6 17295 4 10 5 9 [3] = [] := by
  rw [shape_819]
  rw [leaf_820, leaf_821, leaf_822, leaf_823]
  rfl
