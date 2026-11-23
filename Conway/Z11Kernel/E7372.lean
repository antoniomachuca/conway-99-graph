import Conway.Z11Kernel
import Conway.Z11Kernel.L7373
import Conway.Z11Kernel.L7374
import Conway.Z11Kernel.L7375
import Conway.Z11Kernel.E7376
import Conway.Z11Kernel.L7407
import Conway.Z11Kernel.L7408

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7372 : rowOpen [2015584, 5390714] 4 218 11 29 [11, 15] = true := by
  decide +kernel

theorem step_7372_0 : step 0 [2015584, 5390714] 4 218 11 29 5 [11, 15] = some (5, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_7372_1 : step 1 [2015584, 5390714] 4 218 11 29 5 [11, 15] = some (5, 1514, 10, 28, 5, [10, 14]) := by
  decide +kernel

theorem step_7372_2 : step 2 [2015584, 5390714] 4 218 11 29 5 [11, 15] = some (5, 2810, 9, 25, 5, [9, 13]) := by
  decide +kernel

theorem step_7372_3 : step 3 [2015584, 5390714] 4 218 11 29 5 [11, 15] = some (5, 4106, 8, 20, 5, [8, 12]) := by
  decide +kernel

theorem step_7372_4 : step 4 [2015584, 5390714] 4 218 11 29 5 [11, 15] = some (5, 5402, 7, 13, 5, [7, 11]) := by
  decide +kernel

theorem step_7372_5 : step 5 [2015584, 5390714] 4 218 11 29 5 [11, 15] = some (5, 6698, 6, 4, 5, [6, 10]) := by
  decide +kernel

theorem shape_7372 : search 179 [2015584, 5390714] 4 218 11 29 5 9 [11, 15] =
    (((((search 178 [2015584, 5390714] 5 218 11 29 5 9 [11, 15] ++ search 178 [2015584, 5390714] 5 1514 10 28 5 9 [10, 14]) ++ search 178 [2015584, 5390714] 5 2810 9 25 5 9 [9, 13]) ++ search 178 [2015584, 5390714] 5 4106 8 20 5 9 [8, 12]) ++ search 178 [2015584, 5390714] 5 5402 7 13 5 9 [7, 11]) ++ search 178 [2015584, 5390714] 5 6698 6 4 5 9 [6, 10]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7372]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7372_0, step_7372_1, step_7372_2, step_7372_3, step_7372_4, step_7372_5]

theorem empty_7372 : search 179 [2015584, 5390714] 4 218 11 29 5 9 [11, 15] = [] := by
  rw [shape_7372]
  rw [leaf_7373, leaf_7374, leaf_7375, empty_7376, leaf_7407, leaf_7408]
  rfl
