import Conway.Z11Kernel
import Conway.Z11Kernel.L962
import Conway.Z11Kernel.L963
import Conway.Z11Kernel.L964
import Conway.Z11Kernel.L965

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_961 : rowOpen [337734] 5 303 6 14 [4] = true := by
  decide +kernel

theorem step_961_0 : step 0 [337734] 5 303 6 14 5 [4] = some (6, 303, 6, 14, 5, [4]) := by
  decide +kernel

theorem step_961_1 : step 1 [337734] 5 303 6 14 5 [4] = some (6, 8079, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_961_2 : step 2 [337734] 5 303 6 14 5 [4] = some (6, 15855, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_961_3 : step 3 [337734] 5 303 6 14 5 [4] = some (6, 23631, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_961_4 : step 4 [337734] 5 303 6 14 5 [4] = none := by
  decide +kernel

theorem step_961_5 : step 5 [337734] 5 303 6 14 5 [4] = none := by
  decide +kernel

theorem shape_961 : search 186 [337734] 5 303 6 14 5 9 [4] =
    (((((search 185 [337734] 6 303 6 14 5 9 [4] ++ search 185 [337734] 6 8079 5 13 5 9 [3]) ++ search 185 [337734] 6 15855 4 10 5 9 [2]) ++ search 185 [337734] 6 23631 3 5 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_961]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_961_0, step_961_1, step_961_2, step_961_3, step_961_4, step_961_5]

theorem empty_961 : search 186 [337734] 5 303 6 14 5 9 [4] = [] := by
  rw [shape_961]
  rw [leaf_962, leaf_963, leaf_964, leaf_965]
  rfl
