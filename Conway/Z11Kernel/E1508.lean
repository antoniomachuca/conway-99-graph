import Conway.Z11Kernel
import Conway.Z11Kernel.E1509
import Conway.Z11Kernel.E1533
import Conway.Z11Kernel.L1578
import Conway.Z11Kernel.L1579

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1508 : rowOpen [2015844] 2 16 8 12 [10] = true := by
  decide +kernel

theorem step_1508_0 : step 0 [2015844] 2 16 8 12 5 [10] = some (3, 16, 8, 12, 5, [10]) := by
  decide +kernel

theorem step_1508_1 : step 1 [2015844] 2 16 8 12 5 [10] = some (3, 52, 7, 11, 5, [7]) := by
  decide +kernel

theorem step_1508_2 : step 2 [2015844] 2 16 8 12 5 [10] = some (3, 88, 6, 8, 5, [4]) := by
  decide +kernel

theorem step_1508_3 : step 3 [2015844] 2 16 8 12 5 [10] = some (3, 124, 5, 3, 5, [1]) := by
  decide +kernel

theorem step_1508_4 : step 4 [2015844] 2 16 8 12 5 [10] = none := by
  decide +kernel

theorem step_1508_5 : step 5 [2015844] 2 16 8 12 5 [10] = none := by
  decide +kernel

theorem shape_1508 : search 189 [2015844] 2 16 8 12 5 9 [10] =
    (((((search 188 [2015844] 3 16 8 12 5 9 [10] ++ search 188 [2015844] 3 52 7 11 5 9 [7]) ++ search 188 [2015844] 3 88 6 8 5 9 [4]) ++ search 188 [2015844] 3 124 5 3 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1508]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1508_0, step_1508_1, step_1508_2, step_1508_3, step_1508_4, step_1508_5]

theorem empty_1508 : search 189 [2015844] 2 16 8 12 5 9 [10] = [] := by
  rw [shape_1508]
  rw [empty_1509, empty_1533, leaf_1578, leaf_1579]
  rfl
