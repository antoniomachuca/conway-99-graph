import Conway.Z11Kernel
import Conway.Z11Kernel.L5202
import Conway.Z11Kernel.L5203
import Conway.Z11Kernel.L5204
import Conway.Z11Kernel.E5205

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5201 : rowOpen [2015584, 7335794] 6 26354 5 13 [5, 7] = true := by
  decide +kernel

theorem step_5201_0 : step 0 [2015584, 7335794] 6 26354 5 13 5 [5, 7] = some (7, 26354, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_5201_1 : step 1 [2015584, 7335794] 6 26354 5 13 5 [5, 7] = some (7, 73010, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_5201_2 : step 2 [2015584, 7335794] 6 26354 5 13 5 [5, 7] = some (7, 119666, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_5201_3 : step 3 [2015584, 7335794] 6 26354 5 13 5 [5, 7] = some (7, 166322, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_5201_4 : step 4 [2015584, 7335794] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_5201_5 : step 5 [2015584, 7335794] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_5201 : search 177 [2015584, 7335794] 6 26354 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 7335794] 7 26354 5 13 5 9 [5, 7] ++ search 176 [2015584, 7335794] 7 73010 4 12 5 9 [4, 6]) ++ search 176 [2015584, 7335794] 7 119666 3 9 5 9 [3, 5]) ++ search 176 [2015584, 7335794] 7 166322 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5201]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5201_0, step_5201_1, step_5201_2, step_5201_3, step_5201_4, step_5201_5]

theorem empty_5201 : search 177 [2015584, 7335794] 6 26354 5 13 5 9 [5, 7] = [] := by
  rw [shape_5201]
  rw [leaf_5202, leaf_5203, leaf_5204, empty_5205]
  rfl
