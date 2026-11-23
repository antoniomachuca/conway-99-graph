import Conway.Z11Kernel
import Conway.Z11Kernel.E366

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_365 : rowOpen [112014] 8 943539 0 0 [0] = true := by
  decide +kernel

theorem step_365_0 : step 0 [112014] 8 943539 0 0 5 [0] = some (9, 943539, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_365_1 : step 1 [112014] 8 943539 0 0 5 [0] = none := by
  decide +kernel

theorem step_365_2 : step 2 [112014] 8 943539 0 0 5 [0] = none := by
  decide +kernel

theorem step_365_3 : step 3 [112014] 8 943539 0 0 5 [0] = none := by
  decide +kernel

theorem step_365_4 : step 4 [112014] 8 943539 0 0 5 [0] = none := by
  decide +kernel

theorem step_365_5 : step 5 [112014] 8 943539 0 0 5 [0] = none := by
  decide +kernel

theorem shape_365 : search 183 [112014] 8 943539 0 0 5 9 [0] =
    (((((search 182 [112014] 9 943539 0 0 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_365]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_365_0, step_365_1, step_365_2, step_365_3, step_365_4, step_365_5]

theorem empty_365 : search 183 [112014] 8 943539 0 0 5 9 [0] = [] := by
  rw [shape_365]
  rw [empty_366]
  rfl
