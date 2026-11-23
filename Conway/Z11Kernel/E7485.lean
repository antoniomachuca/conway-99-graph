import Conway.Z11Kernel
import Conway.Z11Kernel.L7486
import Conway.Z11Kernel.L7487
import Conway.Z11Kernel.L7488
import Conway.Z11Kernel.E7489
import Conway.Z11Kernel.L7522
import Conway.Z11Kernel.L7523

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7485 : rowOpen [2015584, 2124794] 4 218 11 29 [11, 15] = true := by
  decide +kernel

theorem step_7485_0 : step 0 [2015584, 2124794] 4 218 11 29 5 [11, 15] = some (5, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_7485_1 : step 1 [2015584, 2124794] 4 218 11 29 5 [11, 15] = some (5, 1514, 10, 28, 5, [10, 14]) := by
  decide +kernel

theorem step_7485_2 : step 2 [2015584, 2124794] 4 218 11 29 5 [11, 15] = some (5, 2810, 9, 25, 5, [9, 13]) := by
  decide +kernel

theorem step_7485_3 : step 3 [2015584, 2124794] 4 218 11 29 5 [11, 15] = some (5, 4106, 8, 20, 5, [8, 12]) := by
  decide +kernel

theorem step_7485_4 : step 4 [2015584, 2124794] 4 218 11 29 5 [11, 15] = some (5, 5402, 7, 13, 5, [7, 11]) := by
  decide +kernel

theorem step_7485_5 : step 5 [2015584, 2124794] 4 218 11 29 5 [11, 15] = some (5, 6698, 6, 4, 5, [6, 10]) := by
  decide +kernel

theorem shape_7485 : search 179 [2015584, 2124794] 4 218 11 29 5 9 [11, 15] =
    (((((search 178 [2015584, 2124794] 5 218 11 29 5 9 [11, 15] ++ search 178 [2015584, 2124794] 5 1514 10 28 5 9 [10, 14]) ++ search 178 [2015584, 2124794] 5 2810 9 25 5 9 [9, 13]) ++ search 178 [2015584, 2124794] 5 4106 8 20 5 9 [8, 12]) ++ search 178 [2015584, 2124794] 5 5402 7 13 5 9 [7, 11]) ++ search 178 [2015584, 2124794] 5 6698 6 4 5 9 [6, 10]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7485]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7485_0, step_7485_1, step_7485_2, step_7485_3, step_7485_4, step_7485_5]

theorem empty_7485 : search 179 [2015584, 2124794] 4 218 11 29 5 9 [11, 15] = [] := by
  rw [shape_7485]
  rw [leaf_7486, leaf_7487, leaf_7488, empty_7489, leaf_7522, leaf_7523]
  rfl
