import Conway.Z11Kernel
import Conway.Z11Kernel.E1534
import Conway.Z11Kernel.L1575
import Conway.Z11Kernel.L1576
import Conway.Z11Kernel.L1577

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1533 : rowOpen [2015844] 3 52 7 11 [7] = true := by
  decide +kernel

theorem step_1533_0 : step 0 [2015844] 3 52 7 11 5 [7] = some (4, 52, 7, 11, 5, [7]) := by
  decide +kernel

theorem step_1533_1 : step 1 [2015844] 3 52 7 11 5 [7] = some (4, 268, 6, 10, 5, [5]) := by
  decide +kernel

theorem step_1533_2 : step 2 [2015844] 3 52 7 11 5 [7] = some (4, 484, 5, 7, 5, [3]) := by
  decide +kernel

theorem step_1533_3 : step 3 [2015844] 3 52 7 11 5 [7] = some (4, 700, 4, 2, 5, [1]) := by
  decide +kernel

theorem step_1533_4 : step 4 [2015844] 3 52 7 11 5 [7] = none := by
  decide +kernel

theorem step_1533_5 : step 5 [2015844] 3 52 7 11 5 [7] = none := by
  decide +kernel

theorem shape_1533 : search 188 [2015844] 3 52 7 11 5 9 [7] =
    (((((search 187 [2015844] 4 52 7 11 5 9 [7] ++ search 187 [2015844] 4 268 6 10 5 9 [5]) ++ search 187 [2015844] 4 484 5 7 5 9 [3]) ++ search 187 [2015844] 4 700 4 2 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1533]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1533_0, step_1533_1, step_1533_2, step_1533_3, step_1533_4, step_1533_5]

theorem empty_1533 : search 188 [2015844] 3 52 7 11 5 9 [7] = [] := by
  rw [shape_1533]
  rw [empty_1534, leaf_1575, leaf_1576, leaf_1577]
  rfl
