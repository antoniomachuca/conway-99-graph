import Conway.Z11Kernel
import Conway.Z11Kernel.L8594
import Conway.Z11Kernel.L8595
import Conway.Z11Kernel.L8596
import Conway.Z11Kernel.L8597
import Conway.Z11Kernel.L8598
import Conway.Z11Kernel.L8599

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8593 : rowOpen [2015584, 3983474] 4 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_8593_0 : step 0 [2015584, 3983474] 4 2 12 30 5 [12, 18] = some (5, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_8593_1 : step 1 [2015584, 3983474] 4 2 12 30 5 [12, 18] = some (5, 1298, 11, 29, 5, [11, 17]) := by
  decide +kernel

theorem step_8593_2 : step 2 [2015584, 3983474] 4 2 12 30 5 [12, 18] = some (5, 2594, 10, 26, 5, [10, 16]) := by
  decide +kernel

theorem step_8593_3 : step 3 [2015584, 3983474] 4 2 12 30 5 [12, 18] = some (5, 3890, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_8593_4 : step 4 [2015584, 3983474] 4 2 12 30 5 [12, 18] = some (5, 5186, 8, 14, 5, [8, 14]) := by
  decide +kernel

theorem step_8593_5 : step 5 [2015584, 3983474] 4 2 12 30 5 [12, 18] = some (5, 6482, 7, 5, 5, [7, 13]) := by
  decide +kernel

theorem shape_8593 : search 179 [2015584, 3983474] 4 2 12 30 5 9 [12, 18] =
    (((((search 178 [2015584, 3983474] 5 2 12 30 5 9 [12, 18] ++ search 178 [2015584, 3983474] 5 1298 11 29 5 9 [11, 17]) ++ search 178 [2015584, 3983474] 5 2594 10 26 5 9 [10, 16]) ++ search 178 [2015584, 3983474] 5 3890 9 21 5 9 [9, 15]) ++ search 178 [2015584, 3983474] 5 5186 8 14 5 9 [8, 14]) ++ search 178 [2015584, 3983474] 5 6482 7 5 5 9 [7, 13]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8593]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8593_0, step_8593_1, step_8593_2, step_8593_3, step_8593_4, step_8593_5]

theorem empty_8593 : search 179 [2015584, 3983474] 4 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_8593]
  rw [leaf_8594, leaf_8595, leaf_8596, leaf_8597, leaf_8598, leaf_8599]
  rfl
