import Conway.Z11Kernel
import Conway.Z11Kernel.E4084
import Conway.Z11Kernel.E4121
import Conway.Z11Kernel.L4127

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4083 : rowOpen [2015584, 3753434] 2 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_4083_0 : step 0 [2015584, 3753434] 2 2 12 30 5 [12, 18] = some (3, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_4083_1 : step 1 [2015584, 3753434] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_4083_2 : step 2 [2015584, 3753434] 2 2 12 30 5 [12, 18] = some (3, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_4083_3 : step 3 [2015584, 3753434] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_4083_4 : step 4 [2015584, 3753434] 2 2 12 30 5 [12, 18] = some (3, 146, 8, 10, 5, [4, 18]) := by
  decide +kernel

theorem step_4083_5 : step 5 [2015584, 3753434] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem shape_4083 : search 181 [2015584, 3753434] 2 2 12 30 5 9 [12, 18] =
    (((((search 180 [2015584, 3753434] 3 2 12 30 5 9 [12, 18] ++ []) ++ search 180 [2015584, 3753434] 3 74 10 24 5 9 [8, 18]) ++ []) ++ search 180 [2015584, 3753434] 3 146 8 10 5 9 [4, 18]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4083]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4083_0, step_4083_1, step_4083_2, step_4083_3, step_4083_4, step_4083_5]

theorem empty_4083 : search 181 [2015584, 3753434] 2 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_4083]
  rw [empty_4084, empty_4121, leaf_4127]
  rfl
