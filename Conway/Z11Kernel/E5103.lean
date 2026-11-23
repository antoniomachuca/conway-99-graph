import Conway.Z11Kernel
import Conway.Z11Kernel.L5104
import Conway.Z11Kernel.E5105
import Conway.Z11Kernel.L5115

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5103 : rowOpen [2015584, 5741714] 6 34130 4 6 [4, 10] = true := by
  decide +kernel

theorem step_5103_0 : step 0 [2015584, 5741714] 6 34130 4 6 5 [4, 10] = some (7, 34130, 4, 6, 5, [4, 10]) := by
  decide +kernel

theorem step_5103_1 : step 1 [2015584, 5741714] 6 34130 4 6 5 [4, 10] = some (7, 80786, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_5103_2 : step 2 [2015584, 5741714] 6 34130 4 6 5 [4, 10] = some (7, 127442, 2, 2, 5, [2, 4]) := by
  decide +kernel

theorem step_5103_3 : step 3 [2015584, 5741714] 6 34130 4 6 5 [4, 10] = none := by
  decide +kernel

theorem step_5103_4 : step 4 [2015584, 5741714] 6 34130 4 6 5 [4, 10] = none := by
  decide +kernel

theorem step_5103_5 : step 5 [2015584, 5741714] 6 34130 4 6 5 [4, 10] = none := by
  decide +kernel

theorem shape_5103 : search 177 [2015584, 5741714] 6 34130 4 6 5 9 [4, 10] =
    (((((search 176 [2015584, 5741714] 7 34130 4 6 5 9 [4, 10] ++ search 176 [2015584, 5741714] 7 80786 3 5 5 9 [3, 7]) ++ search 176 [2015584, 5741714] 7 127442 2 2 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5103]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5103_0, step_5103_1, step_5103_2, step_5103_3, step_5103_4, step_5103_5]

theorem empty_5103 : search 177 [2015584, 5741714] 6 34130 4 6 5 9 [4, 10] = [] := by
  rw [shape_5103]
  rw [leaf_5104, empty_5105, leaf_5115]
  rfl
