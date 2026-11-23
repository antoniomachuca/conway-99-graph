import Conway.Z11Kernel
import Conway.Z11Kernel.L3455
import Conway.Z11Kernel.L3456
import Conway.Z11Kernel.L3457
import Conway.Z11Kernel.E3458

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3454 : rowOpen [2015584, 2444474] 8 578666 3 9 [3, 3] = true := by
  decide +kernel

theorem step_3454_0 : step 0 [2015584, 2444474] 8 578666 3 9 5 [3, 3] = some (9, 578666, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3454_1 : step 1 [2015584, 2444474] 8 578666 3 9 5 [3, 3] = some (9, 2258282, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_3454_2 : step 2 [2015584, 2444474] 8 578666 3 9 5 [3, 3] = some (9, 3937898, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_3454_3 : step 3 [2015584, 2444474] 8 578666 3 9 5 [3, 3] = some (9, 5617514, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3454_4 : step 4 [2015584, 2444474] 8 578666 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_3454_5 : step 5 [2015584, 2444474] 8 578666 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_3454 : search 175 [2015584, 2444474] 8 578666 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2444474] 9 578666 3 9 5 9 [3, 3] ++ search 174 [2015584, 2444474] 9 2258282 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2444474] 9 3937898 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2444474] 9 5617514 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3454]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3454_0, step_3454_1, step_3454_2, step_3454_3, step_3454_4, step_3454_5]

theorem empty_3454 : search 175 [2015584, 2444474] 8 578666 3 9 5 9 [3, 3] = [] := by
  rw [shape_3454]
  rw [leaf_3455, leaf_3456, leaf_3457, empty_3458]
  rfl
