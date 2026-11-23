import Conway.Z11Kernel
import Conway.Z11Kernel.L720
import Conway.Z11Kernel.L721
import Conway.Z11Kernel.L722
import Conway.Z11Kernel.L723
import Conway.Z11Kernel.L724

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_719 : rowOpen [337734] 5 507 7 17 [7] = true := by
  decide +kernel

theorem step_719_0 : step 0 [337734] 5 507 7 17 5 [7] = some (6, 507, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_719_1 : step 1 [337734] 5 507 7 17 5 [7] = some (6, 8283, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_719_2 : step 2 [337734] 5 507 7 17 5 [7] = some (6, 16059, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_719_3 : step 3 [337734] 5 507 7 17 5 [7] = some (6, 23835, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_719_4 : step 4 [337734] 5 507 7 17 5 [7] = some (6, 31611, 3, 1, 5, [3]) := by
  decide +kernel

theorem step_719_5 : step 5 [337734] 5 507 7 17 5 [7] = none := by
  decide +kernel

theorem shape_719 : search 186 [337734] 5 507 7 17 5 9 [7] =
    (((((search 185 [337734] 6 507 7 17 5 9 [7] ++ search 185 [337734] 6 8283 6 16 5 9 [6]) ++ search 185 [337734] 6 16059 5 13 5 9 [5]) ++ search 185 [337734] 6 23835 4 8 5 9 [4]) ++ search 185 [337734] 6 31611 3 1 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_719]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_719_0, step_719_1, step_719_2, step_719_3, step_719_4, step_719_5]

theorem empty_719 : search 186 [337734] 5 507 7 17 5 9 [7] = [] := by
  rw [shape_719]
  rw [leaf_720, leaf_721, leaf_722, leaf_723, leaf_724]
  rfl
