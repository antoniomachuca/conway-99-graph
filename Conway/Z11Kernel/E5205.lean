import Conway.Z11Kernel
import Conway.Z11Kernel.L5206
import Conway.Z11Kernel.L5207
import Conway.Z11Kernel.E5208

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5205 : rowOpen [2015584, 7335794] 7 166322 2 4 [2, 4] = true := by
  decide +kernel

theorem step_5205_0 : step 0 [2015584, 7335794] 7 166322 2 4 5 [2, 4] = some (8, 166322, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_5205_1 : step 1 [2015584, 7335794] 7 166322 2 4 5 [2, 4] = some (8, 446258, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_5205_2 : step 2 [2015584, 7335794] 7 166322 2 4 5 [2, 4] = some (8, 726194, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5205_3 : step 3 [2015584, 7335794] 7 166322 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5205_4 : step 4 [2015584, 7335794] 7 166322 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5205_5 : step 5 [2015584, 7335794] 7 166322 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_5205 : search 176 [2015584, 7335794] 7 166322 2 4 5 9 [2, 4] =
    (((((search 175 [2015584, 7335794] 8 166322 2 4 5 9 [2, 4] ++ search 175 [2015584, 7335794] 8 446258 1 3 5 9 [1, 2]) ++ search 175 [2015584, 7335794] 8 726194 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5205]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5205_0, step_5205_1, step_5205_2, step_5205_3, step_5205_4, step_5205_5]

theorem empty_5205 : search 176 [2015584, 7335794] 7 166322 2 4 5 9 [2, 4] = [] := by
  rw [shape_5205]
  rw [leaf_5206, leaf_5207, empty_5208]
  rfl
