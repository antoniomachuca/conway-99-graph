import Conway.Z11Kernel
import Conway.Z11Kernel.E1502
import Conway.Z11Kernel.E1508

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1501 : rowOpen [2015844] 1 4 10 18 [18] = true := by
  decide +kernel

theorem step_1501_0 : step 0 [2015844] 1 4 10 18 5 [18] = some (2, 4, 10, 18, 5, [18]) := by
  decide +kernel

theorem step_1501_1 : step 1 [2015844] 1 4 10 18 5 [18] = none := by
  decide +kernel

theorem step_1501_2 : step 2 [2015844] 1 4 10 18 5 [18] = some (2, 16, 8, 12, 5, [10]) := by
  decide +kernel

theorem step_1501_3 : step 3 [2015844] 1 4 10 18 5 [18] = none := by
  decide +kernel

theorem step_1501_4 : step 4 [2015844] 1 4 10 18 5 [18] = none := by
  decide +kernel

theorem step_1501_5 : step 5 [2015844] 1 4 10 18 5 [18] = none := by
  decide +kernel

theorem shape_1501 : search 190 [2015844] 1 4 10 18 5 9 [18] =
    (((((search 189 [2015844] 2 4 10 18 5 9 [18] ++ []) ++ search 189 [2015844] 2 16 8 12 5 9 [10]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (1 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1501]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1501_0, step_1501_1, step_1501_2, step_1501_3, step_1501_4, step_1501_5]

theorem empty_1501 : search 190 [2015844] 1 4 10 18 5 9 [18] = [] := by
  rw [shape_1501]
  rw [empty_1502, empty_1508]
  rfl
