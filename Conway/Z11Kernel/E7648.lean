import Conway.Z11Kernel
import Conway.Z11Kernel.L7649
import Conway.Z11Kernel.L7650
import Conway.Z11Kernel.E7651
import Conway.Z11Kernel.L7677
import Conway.Z11Kernel.L7678
import Conway.Z11Kernel.L7679

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7648 : rowOpen [2015584, 4062314] 4 218 11 29 [11, 15] = true := by
  decide +kernel

theorem step_7648_0 : step 0 [2015584, 4062314] 4 218 11 29 5 [11, 15] = some (5, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_7648_1 : step 1 [2015584, 4062314] 4 218 11 29 5 [11, 15] = some (5, 1514, 10, 28, 5, [10, 13]) := by
  decide +kernel

theorem step_7648_2 : step 2 [2015584, 4062314] 4 218 11 29 5 [11, 15] = some (5, 2810, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_7648_3 : step 3 [2015584, 4062314] 4 218 11 29 5 [11, 15] = some (5, 4106, 8, 20, 5, [8, 9]) := by
  decide +kernel

theorem step_7648_4 : step 4 [2015584, 4062314] 4 218 11 29 5 [11, 15] = some (5, 5402, 7, 13, 5, [7, 7]) := by
  decide +kernel

theorem step_7648_5 : step 5 [2015584, 4062314] 4 218 11 29 5 [11, 15] = some (5, 6698, 6, 4, 5, [6, 5]) := by
  decide +kernel

theorem shape_7648 : search 179 [2015584, 4062314] 4 218 11 29 5 9 [11, 15] =
    (((((search 178 [2015584, 4062314] 5 218 11 29 5 9 [11, 15] ++ search 178 [2015584, 4062314] 5 1514 10 28 5 9 [10, 13]) ++ search 178 [2015584, 4062314] 5 2810 9 25 5 9 [9, 11]) ++ search 178 [2015584, 4062314] 5 4106 8 20 5 9 [8, 9]) ++ search 178 [2015584, 4062314] 5 5402 7 13 5 9 [7, 7]) ++ search 178 [2015584, 4062314] 5 6698 6 4 5 9 [6, 5]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7648]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7648_0, step_7648_1, step_7648_2, step_7648_3, step_7648_4, step_7648_5]

theorem empty_7648 : search 179 [2015584, 4062314] 4 218 11 29 5 9 [11, 15] = [] := by
  rw [shape_7648]
  rw [leaf_7649, leaf_7650, empty_7651, leaf_7677, leaf_7678, leaf_7679]
  rfl
