import Conway.Z11Kernel
import Conway.Z11Kernel.L5150
import Conway.Z11Kernel.L5151
import Conway.Z11Kernel.E5152

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5149 : rowOpen [2015584, 4342034] 8 360722 2 4 [2, 4] = true := by
  decide +kernel

theorem step_5149_0 : step 0 [2015584, 4342034] 8 360722 2 4 5 [2, 4] = some (9, 360722, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_5149_1 : step 1 [2015584, 4342034] 8 360722 2 4 5 [2, 4] = some (9, 2040338, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_5149_2 : step 2 [2015584, 4342034] 8 360722 2 4 5 [2, 4] = some (9, 3719954, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5149_3 : step 3 [2015584, 4342034] 8 360722 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5149_4 : step 4 [2015584, 4342034] 8 360722 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5149_5 : step 5 [2015584, 4342034] 8 360722 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_5149 : search 175 [2015584, 4342034] 8 360722 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4342034] 9 360722 2 4 5 9 [2, 4] ++ search 174 [2015584, 4342034] 9 2040338 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4342034] 9 3719954 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5149]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5149_0, step_5149_1, step_5149_2, step_5149_3, step_5149_4, step_5149_5]

theorem empty_5149 : search 175 [2015584, 4342034] 8 360722 2 4 5 9 [2, 4] = [] := by
  rw [shape_5149]
  rw [leaf_5150, leaf_5151, empty_5152]
  rfl
