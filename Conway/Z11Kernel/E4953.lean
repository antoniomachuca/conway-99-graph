import Conway.Z11Kernel
import Conway.Z11Kernel.E4954
import Conway.Z11Kernel.L4977
import Conway.Z11Kernel.L4978

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4953 : rowOpen [2015584, 3765314] 5 4322 7 17 [7, 11] = true := by
  decide +kernel

theorem step_4953_0 : step 0 [2015584, 3765314] 5 4322 7 17 5 [7, 11] = some (6, 4322, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_4953_1 : step 1 [2015584, 3765314] 5 4322 7 17 5 [7, 11] = some (6, 12098, 6, 16, 5, [6, 7]) := by
  decide +kernel

theorem step_4953_2 : step 2 [2015584, 3765314] 5 4322 7 17 5 [7, 11] = some (6, 19874, 5, 13, 5, [5, 3]) := by
  decide +kernel

theorem step_4953_3 : step 3 [2015584, 3765314] 5 4322 7 17 5 [7, 11] = none := by
  decide +kernel

theorem step_4953_4 : step 4 [2015584, 3765314] 5 4322 7 17 5 [7, 11] = none := by
  decide +kernel

theorem step_4953_5 : step 5 [2015584, 3765314] 5 4322 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_4953 : search 178 [2015584, 3765314] 5 4322 7 17 5 9 [7, 11] =
    (((((search 177 [2015584, 3765314] 6 4322 7 17 5 9 [7, 11] ++ search 177 [2015584, 3765314] 6 12098 6 16 5 9 [6, 7]) ++ search 177 [2015584, 3765314] 6 19874 5 13 5 9 [5, 3]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4953]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4953_0, step_4953_1, step_4953_2, step_4953_3, step_4953_4, step_4953_5]

theorem empty_4953 : search 178 [2015584, 3765314] 5 4322 7 17 5 9 [7, 11] = [] := by
  rw [shape_4953]
  rw [empty_4954, leaf_4977, leaf_4978]
  rfl
