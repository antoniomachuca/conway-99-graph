import Conway.Z11Kernel
import Conway.Z11Kernel.L5918
import Conway.Z11Kernel.E5919
import Conway.Z11Kernel.L5938

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5917 : rowOpen [2015584, 3525554] 6 10802 7 21 [7, 7] = true := by
  decide +kernel

theorem step_5917_0 : step 0 [2015584, 3525554] 6 10802 7 21 5 [7, 7] = some (7, 10802, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_5917_1 : step 1 [2015584, 3525554] 6 10802 7 21 5 [7, 7] = some (7, 57458, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_5917_2 : step 2 [2015584, 3525554] 6 10802 7 21 5 [7, 7] = some (7, 104114, 5, 17, 5, [5, 1]) := by
  decide +kernel

theorem step_5917_3 : step 3 [2015584, 3525554] 6 10802 7 21 5 [7, 7] = none := by
  decide +kernel

theorem step_5917_4 : step 4 [2015584, 3525554] 6 10802 7 21 5 [7, 7] = none := by
  decide +kernel

theorem step_5917_5 : step 5 [2015584, 3525554] 6 10802 7 21 5 [7, 7] = none := by
  decide +kernel

theorem shape_5917 : search 177 [2015584, 3525554] 6 10802 7 21 5 9 [7, 7] =
    (((((search 176 [2015584, 3525554] 7 10802 7 21 5 9 [7, 7] ++ search 176 [2015584, 3525554] 7 57458 6 20 5 9 [6, 4]) ++ search 176 [2015584, 3525554] 7 104114 5 17 5 9 [5, 1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5917]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5917_0, step_5917_1, step_5917_2, step_5917_3, step_5917_4, step_5917_5]

theorem empty_5917 : search 177 [2015584, 3525554] 6 10802 7 21 5 9 [7, 7] = [] := by
  rw [shape_5917]
  rw [leaf_5918, empty_5919, leaf_5938]
  rfl
