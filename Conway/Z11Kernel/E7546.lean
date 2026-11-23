import Conway.Z11Kernel
import Conway.Z11Kernel.L7547
import Conway.Z11Kernel.L7548
import Conway.Z11Kernel.E7549
import Conway.Z11Kernel.L7574
import Conway.Z11Kernel.L7575
import Conway.Z11Kernel.L7576

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7546 : rowOpen [2015584, 5695274] 4 218 11 29 [11, 15] = true := by
  decide +kernel

theorem step_7546_0 : step 0 [2015584, 5695274] 4 218 11 29 5 [11, 15] = some (5, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_7546_1 : step 1 [2015584, 5695274] 4 218 11 29 5 [11, 15] = some (5, 1514, 10, 28, 5, [10, 13]) := by
  decide +kernel

theorem step_7546_2 : step 2 [2015584, 5695274] 4 218 11 29 5 [11, 15] = some (5, 2810, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_7546_3 : step 3 [2015584, 5695274] 4 218 11 29 5 [11, 15] = some (5, 4106, 8, 20, 5, [8, 9]) := by
  decide +kernel

theorem step_7546_4 : step 4 [2015584, 5695274] 4 218 11 29 5 [11, 15] = some (5, 5402, 7, 13, 5, [7, 7]) := by
  decide +kernel

theorem step_7546_5 : step 5 [2015584, 5695274] 4 218 11 29 5 [11, 15] = some (5, 6698, 6, 4, 5, [6, 5]) := by
  decide +kernel

theorem shape_7546 : search 179 [2015584, 5695274] 4 218 11 29 5 9 [11, 15] =
    (((((search 178 [2015584, 5695274] 5 218 11 29 5 9 [11, 15] ++ search 178 [2015584, 5695274] 5 1514 10 28 5 9 [10, 13]) ++ search 178 [2015584, 5695274] 5 2810 9 25 5 9 [9, 11]) ++ search 178 [2015584, 5695274] 5 4106 8 20 5 9 [8, 9]) ++ search 178 [2015584, 5695274] 5 5402 7 13 5 9 [7, 7]) ++ search 178 [2015584, 5695274] 5 6698 6 4 5 9 [6, 5]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7546]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7546_0, step_7546_1, step_7546_2, step_7546_3, step_7546_4, step_7546_5]

theorem empty_7546 : search 179 [2015584, 5695274] 4 218 11 29 5 9 [11, 15] = [] := by
  rw [shape_7546]
  rw [leaf_7547, leaf_7548, empty_7549, leaf_7574, leaf_7575, leaf_7576]
  rfl
