import Conway.Z11Kernel
import Conway.Z11Kernel.L709
import Conway.Z11Kernel.L710
import Conway.Z11Kernel.L711
import Conway.Z11Kernel.L712

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_708 : rowOpen [337734] 6 11955 4 10 [3] = true := by
  decide +kernel

theorem step_708_0 : step 0 [337734] 6 11955 4 10 5 [3] = some (7, 11955, 4, 10, 5, [3]) := by
  decide +kernel

theorem step_708_1 : step 1 [337734] 6 11955 4 10 5 [3] = some (7, 58611, 3, 9, 5, [2]) := by
  decide +kernel

theorem step_708_2 : step 2 [337734] 6 11955 4 10 5 [3] = some (7, 105267, 2, 6, 5, [1]) := by
  decide +kernel

theorem step_708_3 : step 3 [337734] 6 11955 4 10 5 [3] = some (7, 151923, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_708_4 : step 4 [337734] 6 11955 4 10 5 [3] = none := by
  decide +kernel

theorem step_708_5 : step 5 [337734] 6 11955 4 10 5 [3] = none := by
  decide +kernel

theorem shape_708 : search 185 [337734] 6 11955 4 10 5 9 [3] =
    (((((search 184 [337734] 7 11955 4 10 5 9 [3] ++ search 184 [337734] 7 58611 3 9 5 9 [2]) ++ search 184 [337734] 7 105267 2 6 5 9 [1]) ++ search 184 [337734] 7 151923 1 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_708]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_708_0, step_708_1, step_708_2, step_708_3, step_708_4, step_708_5]

theorem empty_708 : search 185 [337734] 6 11955 4 10 5 9 [3] = [] := by
  rw [shape_708]
  rw [leaf_709, leaf_710, leaf_711, leaf_712]
  rfl
