import Conway.Z11Kernel
import Conway.Z11Kernel.L924
import Conway.Z11Kernel.L925
import Conway.Z11Kernel.L926
import Conway.Z11Kernel.E927

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_923 : rowOpen [337734] 8 95091 3 9 [0] = true := by
  decide +kernel

theorem step_923_0 : step 0 [337734] 8 95091 3 9 5 [0] = some (9, 95091, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_923_1 : step 1 [337734] 8 95091 3 9 5 [0] = some (9, 1774707, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_923_2 : step 2 [337734] 8 95091 3 9 5 [0] = some (9, 3454323, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_923_3 : step 3 [337734] 8 95091 3 9 5 [0] = some (9, 5133939, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_923_4 : step 4 [337734] 8 95091 3 9 5 [0] = none := by
  decide +kernel

theorem step_923_5 : step 5 [337734] 8 95091 3 9 5 [0] = none := by
  decide +kernel

theorem shape_923 : search 183 [337734] 8 95091 3 9 5 9 [0] =
    (((((search 182 [337734] 9 95091 3 9 5 9 [0] ++ search 182 [337734] 9 1774707 2 8 5 9 [0]) ++ search 182 [337734] 9 3454323 1 5 5 9 [0]) ++ search 182 [337734] 9 5133939 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_923]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_923_0, step_923_1, step_923_2, step_923_3, step_923_4, step_923_5]

theorem empty_923 : search 183 [337734] 8 95091 3 9 5 9 [0] = [] := by
  rw [shape_923]
  rw [leaf_924, leaf_925, leaf_926, empty_927]
  rfl
