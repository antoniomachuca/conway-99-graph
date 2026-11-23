import Conway.Z11Kernel
import Conway.Z11Kernel.L8498
import Conway.Z11Kernel.E8499

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8497 : rowOpen [2015584] 7 74522 2 2 [2] = true := by
  decide +kernel

theorem step_8497_0 : step 0 [2015584] 7 74522 2 2 5 [2] = some (8, 74522, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_8497_1 : step 1 [2015584] 7 74522 2 2 5 [2] = some (8, 354458, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_8497_2 : step 2 [2015584] 7 74522 2 2 5 [2] = none := by
  decide +kernel

theorem step_8497_3 : step 3 [2015584] 7 74522 2 2 5 [2] = none := by
  decide +kernel

theorem step_8497_4 : step 4 [2015584] 7 74522 2 2 5 [2] = none := by
  decide +kernel

theorem step_8497_5 : step 5 [2015584] 7 74522 2 2 5 [2] = none := by
  decide +kernel

theorem shape_8497 : search 184 [2015584] 7 74522 2 2 5 9 [2] =
    (((((search 183 [2015584] 8 74522 2 2 5 9 [2] ++ search 183 [2015584] 8 354458 1 1 5 9 [1]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8497]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8497_0, step_8497_1, step_8497_2, step_8497_3, step_8497_4, step_8497_5]

theorem empty_8497 : search 184 [2015584] 7 74522 2 2 5 9 [2] = [] := by
  rw [shape_8497]
  rw [leaf_8498, empty_8499]
  rfl
