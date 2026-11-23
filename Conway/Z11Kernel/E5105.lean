import Conway.Z11Kernel
import Conway.Z11Kernel.L5106
import Conway.Z11Kernel.L5107
import Conway.Z11Kernel.E5108

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5105 : rowOpen [2015584, 5741714] 7 80786 3 5 [3, 7] = true := by
  decide +kernel

theorem step_5105_0 : step 0 [2015584, 5741714] 7 80786 3 5 5 [3, 7] = some (8, 80786, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_5105_1 : step 1 [2015584, 5741714] 7 80786 3 5 5 [3, 7] = some (8, 360722, 2, 4, 5, [2, 5]) := by
  decide +kernel

theorem step_5105_2 : step 2 [2015584, 5741714] 7 80786 3 5 5 [3, 7] = some (8, 640658, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_5105_3 : step 3 [2015584, 5741714] 7 80786 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_5105_4 : step 4 [2015584, 5741714] 7 80786 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_5105_5 : step 5 [2015584, 5741714] 7 80786 3 5 5 [3, 7] = none := by
  decide +kernel

theorem shape_5105 : search 176 [2015584, 5741714] 7 80786 3 5 5 9 [3, 7] =
    (((((search 175 [2015584, 5741714] 8 80786 3 5 5 9 [3, 7] ++ search 175 [2015584, 5741714] 8 360722 2 4 5 9 [2, 5]) ++ search 175 [2015584, 5741714] 8 640658 1 1 5 9 [1, 3]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5105]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5105_0, step_5105_1, step_5105_2, step_5105_3, step_5105_4, step_5105_5]

theorem empty_5105 : search 176 [2015584, 5741714] 7 80786 3 5 5 9 [3, 7] = [] := by
  rw [shape_5105]
  rw [leaf_5106, leaf_5107, empty_5108]
  rfl
