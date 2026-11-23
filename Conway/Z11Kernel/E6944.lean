import Conway.Z11Kernel
import Conway.Z11Kernel.L6945
import Conway.Z11Kernel.L6946
import Conway.Z11Kernel.L6947
import Conway.Z11Kernel.E6948

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6944 : rowOpen [2015584, 2074034] 8 949106 3 9 [3, 3] = true := by
  decide +kernel

theorem step_6944_0 : step 0 [2015584, 2074034] 8 949106 3 9 5 [3, 3] = some (9, 949106, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_6944_1 : step 1 [2015584, 2074034] 8 949106 3 9 5 [3, 3] = some (9, 2628722, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_6944_2 : step 2 [2015584, 2074034] 8 949106 3 9 5 [3, 3] = some (9, 4308338, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_6944_3 : step 3 [2015584, 2074034] 8 949106 3 9 5 [3, 3] = some (9, 5987954, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6944_4 : step 4 [2015584, 2074034] 8 949106 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_6944_5 : step 5 [2015584, 2074034] 8 949106 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_6944 : search 175 [2015584, 2074034] 8 949106 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2074034] 9 949106 3 9 5 9 [3, 3] ++ search 174 [2015584, 2074034] 9 2628722 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2074034] 9 4308338 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2074034] 9 5987954 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6944]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6944_0, step_6944_1, step_6944_2, step_6944_3, step_6944_4, step_6944_5]

theorem empty_6944 : search 175 [2015584, 2074034] 8 949106 3 9 5 9 [3, 3] = [] := by
  rw [shape_6944]
  rw [leaf_6945, leaf_6946, leaf_6947, empty_6948]
  rfl
