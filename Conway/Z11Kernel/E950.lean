import Conway.Z11Kernel
import Conway.Z11Kernel.L951
import Conway.Z11Kernel.L952
import Conway.Z11Kernel.L953
import Conway.Z11Kernel.L954

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_950 : rowOpen [337734] 6 1383 6 14 [5] = true := by
  decide +kernel

theorem step_950_0 : step 0 [337734] 6 1383 6 14 5 [5] = some (7, 1383, 6, 14, 5, [5]) := by
  decide +kernel

theorem step_950_1 : step 1 [337734] 6 1383 6 14 5 [5] = some (7, 48039, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_950_2 : step 2 [337734] 6 1383 6 14 5 [5] = some (7, 94695, 4, 10, 5, [3]) := by
  decide +kernel

theorem step_950_3 : step 3 [337734] 6 1383 6 14 5 [5] = some (7, 141351, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_950_4 : step 4 [337734] 6 1383 6 14 5 [5] = none := by
  decide +kernel

theorem step_950_5 : step 5 [337734] 6 1383 6 14 5 [5] = none := by
  decide +kernel

theorem shape_950 : search 185 [337734] 6 1383 6 14 5 9 [5] =
    (((((search 184 [337734] 7 1383 6 14 5 9 [5] ++ search 184 [337734] 7 48039 5 13 5 9 [4]) ++ search 184 [337734] 7 94695 4 10 5 9 [3]) ++ search 184 [337734] 7 141351 3 5 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_950]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_950_0, step_950_1, step_950_2, step_950_3, step_950_4, step_950_5]

theorem empty_950 : search 185 [337734] 6 1383 6 14 5 9 [5] = [] := by
  rw [shape_950]
  rw [leaf_951, leaf_952, leaf_953, leaf_954]
  rfl
