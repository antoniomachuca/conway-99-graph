import Conway.Z11Kernel
import Conway.Z11Kernel.L1557
import Conway.Z11Kernel.E1558
import Conway.Z11Kernel.L1562

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1556 : rowOpen [2015844] 6 16900 4 6 [4] = true := by
  decide +kernel

theorem step_1556_0 : step 0 [2015844] 6 16900 4 6 5 [4] = some (7, 16900, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_1556_1 : step 1 [2015844] 6 16900 4 6 5 [4] = some (7, 63556, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_1556_2 : step 2 [2015844] 6 16900 4 6 5 [4] = some (7, 110212, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_1556_3 : step 3 [2015844] 6 16900 4 6 5 [4] = none := by
  decide +kernel

theorem step_1556_4 : step 4 [2015844] 6 16900 4 6 5 [4] = none := by
  decide +kernel

theorem step_1556_5 : step 5 [2015844] 6 16900 4 6 5 [4] = none := by
  decide +kernel

theorem shape_1556 : search 185 [2015844] 6 16900 4 6 5 9 [4] =
    (((((search 184 [2015844] 7 16900 4 6 5 9 [4] ++ search 184 [2015844] 7 63556 3 5 5 9 [3]) ++ search 184 [2015844] 7 110212 2 2 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1556]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1556_0, step_1556_1, step_1556_2, step_1556_3, step_1556_4, step_1556_5]

theorem empty_1556 : search 185 [2015844] 6 16900 4 6 5 9 [4] = [] := by
  rw [shape_1556]
  rw [leaf_1557, empty_1558, leaf_1562]
  rfl
