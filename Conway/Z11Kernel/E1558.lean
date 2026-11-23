import Conway.Z11Kernel
import Conway.Z11Kernel.L1559
import Conway.Z11Kernel.L1560
import Conway.Z11Kernel.L1561

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1558 : rowOpen [2015844] 7 63556 3 5 [3] = true := by
  decide +kernel

theorem step_1558_0 : step 0 [2015844] 7 63556 3 5 5 [3] = some (8, 63556, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_1558_1 : step 1 [2015844] 7 63556 3 5 5 [3] = some (8, 343492, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_1558_2 : step 2 [2015844] 7 63556 3 5 5 [3] = some (8, 623428, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_1558_3 : step 3 [2015844] 7 63556 3 5 5 [3] = none := by
  decide +kernel

theorem step_1558_4 : step 4 [2015844] 7 63556 3 5 5 [3] = none := by
  decide +kernel

theorem step_1558_5 : step 5 [2015844] 7 63556 3 5 5 [3] = none := by
  decide +kernel

theorem shape_1558 : search 184 [2015844] 7 63556 3 5 5 9 [3] =
    (((((search 183 [2015844] 8 63556 3 5 5 9 [3] ++ search 183 [2015844] 8 343492 2 4 5 9 [2]) ++ search 183 [2015844] 8 623428 1 1 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1558]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1558_0, step_1558_1, step_1558_2, step_1558_3, step_1558_4, step_1558_5]

theorem empty_1558 : search 184 [2015844] 7 63556 3 5 5 9 [3] = [] := by
  rw [shape_1558]
  rw [leaf_1559, leaf_1560, leaf_1561]
  rfl
