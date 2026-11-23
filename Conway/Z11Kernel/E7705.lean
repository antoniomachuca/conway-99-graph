import Conway.Z11Kernel
import Conway.Z11Kernel.L7706
import Conway.Z11Kernel.L7707
import Conway.Z11Kernel.E7708
import Conway.Z11Kernel.L7734
import Conway.Z11Kernel.L7735
import Conway.Z11Kernel.L7736

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7705 : rowOpen [2015584, 5617514] 4 218 11 29 [11, 15] = true := by
  decide +kernel

theorem step_7705_0 : step 0 [2015584, 5617514] 4 218 11 29 5 [11, 15] = some (5, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_7705_1 : step 1 [2015584, 5617514] 4 218 11 29 5 [11, 15] = some (5, 1514, 10, 28, 5, [10, 13]) := by
  decide +kernel

theorem step_7705_2 : step 2 [2015584, 5617514] 4 218 11 29 5 [11, 15] = some (5, 2810, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_7705_3 : step 3 [2015584, 5617514] 4 218 11 29 5 [11, 15] = some (5, 4106, 8, 20, 5, [8, 9]) := by
  decide +kernel

theorem step_7705_4 : step 4 [2015584, 5617514] 4 218 11 29 5 [11, 15] = some (5, 5402, 7, 13, 5, [7, 7]) := by
  decide +kernel

theorem step_7705_5 : step 5 [2015584, 5617514] 4 218 11 29 5 [11, 15] = some (5, 6698, 6, 4, 5, [6, 5]) := by
  decide +kernel

theorem shape_7705 : search 179 [2015584, 5617514] 4 218 11 29 5 9 [11, 15] =
    (((((search 178 [2015584, 5617514] 5 218 11 29 5 9 [11, 15] ++ search 178 [2015584, 5617514] 5 1514 10 28 5 9 [10, 13]) ++ search 178 [2015584, 5617514] 5 2810 9 25 5 9 [9, 11]) ++ search 178 [2015584, 5617514] 5 4106 8 20 5 9 [8, 9]) ++ search 178 [2015584, 5617514] 5 5402 7 13 5 9 [7, 7]) ++ search 178 [2015584, 5617514] 5 6698 6 4 5 9 [6, 5]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7705]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7705_0, step_7705_1, step_7705_2, step_7705_3, step_7705_4, step_7705_5]

theorem empty_7705 : search 179 [2015584, 5617514] 4 218 11 29 5 9 [11, 15] = [] := by
  rw [shape_7705]
  rw [leaf_7706, leaf_7707, empty_7708, leaf_7734, leaf_7735, leaf_7736]
  rfl
