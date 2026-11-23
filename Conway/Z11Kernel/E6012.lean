import Conway.Z11Kernel
import Conway.Z11Kernel.L6013
import Conway.Z11Kernel.L6014
import Conway.Z11Kernel.L6015
import Conway.Z11Kernel.E6016

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6012 : rowOpen [2015584, 3719954] 7 142994 5 13 [5, 7] = true := by
  decide +kernel

theorem step_6012_0 : step 0 [2015584, 3719954] 7 142994 5 13 5 [5, 7] = some (8, 142994, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_6012_1 : step 1 [2015584, 3719954] 7 142994 5 13 5 [5, 7] = some (8, 422930, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_6012_2 : step 2 [2015584, 3719954] 7 142994 5 13 5 [5, 7] = some (8, 702866, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_6012_3 : step 3 [2015584, 3719954] 7 142994 5 13 5 [5, 7] = some (8, 982802, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6012_4 : step 4 [2015584, 3719954] 7 142994 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_6012_5 : step 5 [2015584, 3719954] 7 142994 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_6012 : search 176 [2015584, 3719954] 7 142994 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 3719954] 8 142994 5 13 5 9 [5, 7] ++ search 175 [2015584, 3719954] 8 422930 4 12 5 9 [4, 6]) ++ search 175 [2015584, 3719954] 8 702866 3 9 5 9 [3, 5]) ++ search 175 [2015584, 3719954] 8 982802 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6012]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6012_0, step_6012_1, step_6012_2, step_6012_3, step_6012_4, step_6012_5]

theorem empty_6012 : search 176 [2015584, 3719954] 7 142994 5 13 5 9 [5, 7] = [] := by
  rw [shape_6012]
  rw [leaf_6013, leaf_6014, leaf_6015, empty_6016]
  rfl
