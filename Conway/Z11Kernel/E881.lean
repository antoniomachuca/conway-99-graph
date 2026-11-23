import Conway.Z11Kernel
import Conway.Z11Kernel.E882
import Conway.Z11Kernel.L887
import Conway.Z11Kernel.L888
import Conway.Z11Kernel.L889

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_881 : rowOpen [337734] 5 2859 5 13 [3] = true := by
  decide +kernel

theorem step_881_0 : step 0 [337734] 5 2859 5 13 5 [3] = some (6, 2859, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_881_1 : step 1 [337734] 5 2859 5 13 5 [3] = some (6, 10635, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_881_2 : step 2 [337734] 5 2859 5 13 5 [3] = some (6, 18411, 3, 9, 5, [1]) := by
  decide +kernel

theorem step_881_3 : step 3 [337734] 5 2859 5 13 5 [3] = some (6, 26187, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_881_4 : step 4 [337734] 5 2859 5 13 5 [3] = none := by
  decide +kernel

theorem step_881_5 : step 5 [337734] 5 2859 5 13 5 [3] = none := by
  decide +kernel

theorem shape_881 : search 186 [337734] 5 2859 5 13 5 9 [3] =
    (((((search 185 [337734] 6 2859 5 13 5 9 [3] ++ search 185 [337734] 6 10635 4 12 5 9 [2]) ++ search 185 [337734] 6 18411 3 9 5 9 [1]) ++ search 185 [337734] 6 26187 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_881]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_881_0, step_881_1, step_881_2, step_881_3, step_881_4, step_881_5]

theorem empty_881 : search 186 [337734] 5 2859 5 13 5 9 [3] = [] := by
  rw [shape_881]
  rw [empty_882, leaf_887, leaf_888, leaf_889]
  rfl
