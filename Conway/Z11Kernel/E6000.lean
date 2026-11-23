import Conway.Z11Kernel
import Conway.Z11Kernel.E6001
import Conway.Z11Kernel.E6039
import Conway.Z11Kernel.L6045

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6000 : rowOpen [2015584, 3719954] 2 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_6000_0 : step 0 [2015584, 3719954] 2 2 12 30 5 [12, 18] = some (3, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_6000_1 : step 1 [2015584, 3719954] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_6000_2 : step 2 [2015584, 3719954] 2 2 12 30 5 [12, 18] = some (3, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_6000_3 : step 3 [2015584, 3719954] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_6000_4 : step 4 [2015584, 3719954] 2 2 12 30 5 [12, 18] = some (3, 146, 8, 10, 5, [4, 18]) := by
  decide +kernel

theorem step_6000_5 : step 5 [2015584, 3719954] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem shape_6000 : search 181 [2015584, 3719954] 2 2 12 30 5 9 [12, 18] =
    (((((search 180 [2015584, 3719954] 3 2 12 30 5 9 [12, 18] ++ []) ++ search 180 [2015584, 3719954] 3 74 10 24 5 9 [8, 18]) ++ []) ++ search 180 [2015584, 3719954] 3 146 8 10 5 9 [4, 18]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6000]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6000_0, step_6000_1, step_6000_2, step_6000_3, step_6000_4, step_6000_5]

theorem empty_6000 : search 181 [2015584, 3719954] 2 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_6000]
  rw [empty_6001, empty_6039, leaf_6045]
  rfl
